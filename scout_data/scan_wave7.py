import urllib.request
import yaml
import os
import re
import json
import subprocess

fc_repo = r'C:\Users\Kerem\.gemini\antigravity\scratch\formal-conjectures-pr'
toolchain_local = open(os.path.join(fc_repo, 'lean-toolchain'), encoding='utf-8').read().strip()
toolchain_upstream = subprocess.check_output(
    ['git', '-C', fc_repo, 'show', 'FETCH_HEAD:lean-toolchain'], text=True
).strip()
print(f"Toolchain local: {toolchain_local} | upstream: {toolchain_upstream}")

url = 'https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml'
raw_yaml = urllib.request.urlopen(url, timeout=20).read().decode('utf-8')
scratch_dir = r'C:\Users\Kerem\.gemini\antigravity\brain\d05eb33c-51dc-4395-9d03-26b886d4c0a4\scratch'
os.makedirs(scratch_dir, exist_ok=True)
open(os.path.join(scratch_dir, 'problems.yaml'), 'w', encoding='utf-8').write(raw_yaml)

problems = yaml.safe_load(raw_yaml)
prob_map = {str(p.get('number')): p for p in problems}
print("Total problems in teorth/erdosproblems:", len(prob_map))

# Check all non-closed states in problems.yaml
from collections import Counter
states = Counter(p.get('status', {}).get('state', 'unknown') for p in problems)
print("States distribution:", dict(states))

# List all falsifiable / decidable / verifiable across ALL teorth/erdosproblems
for target_state in ['falsifiable', 'decidable', 'verifiable']:
    items = [p for p in problems if p.get('status', {}).get('state') == target_state]
    print(f"\n=== ALL {target_state.upper()} ({len(items)}) ===")
    for p in items:
        num = str(p.get('number'))
        fc_path = os.path.join(fc_repo, 'FormalConjectures', 'ErdosProblems', f'{num}.lean')
        in_fc = os.path.exists(fc_path)
        fc_open = False
        if in_fc:
            txt = open(fc_path, encoding='utf-8').read()
            fc_open = 'category research open' in txt
        print(f"  #{num} | prize={p.get('prize','no')} | in_fc={in_fc} (open={fc_open}) | tags={p.get('tags',[])}")

# Also scan FormalConjectures files from FETCH_HEAD for problems with parameterized/finite open variants!
ls_tree = subprocess.check_output(
    ['git', '-C', fc_repo, 'ls-tree', '--name-only', 'FETCH_HEAD', 'FormalConjectures/ErdosProblems/'],
    text=True
).splitlines()
print(f"\nUpstream FormalConjectures Erdos files: {len(ls_tree)}")

interesting_fc = []
for rel_path in ls_tree:
    if not rel_path.endswith('.lean'):
        continue
    num = os.path.basename(rel_path)[:-5]
    p = prob_map.get(num, {})
    st = p.get('status', {}).get('state', 'unknown')
    if st not in ('open', 'falsifiable', 'decidable', 'verifiable'):
        continue
    txt = subprocess.check_output(['git', '-C', fc_repo, 'show', f'FETCH_HEAD:{rel_path}'], text=True, errors='replace')
    if 'category research open' not in txt:
        continue
    # Look for concrete small-parameter or finite cues: variants, specific numbers, SimpleGraph, Finset, Nat, etc.
    open_blocks = re.findall(r'@\[category research open[^\]]*\][\s\S]*?:=\s*by', txt)
    finite_score = 0
    reasons = []
    if st in ('falsifiable', 'decidable', 'verifiable'):
        finite_score += 5
        reasons.append(f"state:{st}")
    if 'variants' in txt and len(open_blocks) >= 2:
        finite_score += 2
        reasons.append(f"open_blocks:{len(open_blocks)}")
    if re.search(r'∀\s*\(?[nkrmN]\b.*≤|∃\s*\(?[nkrmNG]\b', txt):
        finite_score += 2
        reasons.append("quantifier_witness_or_bounded")
    if 'Filter.atTop' not in txt and 'Tendsto' not in txt and 'Asymptotics' not in txt:
        finite_score += 3
        reasons.append("non_asymptotic")
    if p.get('prize', 'no') not in ('no', None, '', '$0'):
        finite_score += 1
        reasons.append(f"prize:{p.get('prize')}")
    interesting_fc.append({
        'num': int(num) if num.isdigit() else num,
        'state': st,
        'prize': p.get('prize', 'no'),
        'tags': p.get('tags', []),
        'score': finite_score,
        'reasons': reasons,
        'open_count': len(open_blocks),
        'solved_count': txt.count('category research solved'),
    })

interesting_fc.sort(key=lambda x: (-x['score'], -x['solved_count'], x['num']))
json.dump(interesting_fc, open(os.path.join(scratch_dir, 'interesting_fc.json'), 'w', encoding='utf-8'), indent=2)
print("\n=== TOP 35 NON-ASYMPTOTIC / FINITE / VARIANT TARGETS IN FORMAL-CONJECTURES ===")
for item in interesting_fc[:35]:
    print(f"  #{item['num']:4} | score={item['score']} | state={item['state']} | prize={item['prize']} | open={item['open_count']} solved={item['solved_count']} | {item['tags']} | {item['reasons']}")
