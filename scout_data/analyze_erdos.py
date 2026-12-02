import yaml, re
from collections import Counter, defaultdict

path = r"C:\Users\Kerem\.gemini\antigravity\brain\d05eb33c-51dc-4395-9d03-26b886d4c0a4\scratch\problems.yaml"
with open(path, "r", encoding="utf-8") as f:
    data = yaml.safe_load(f)

print(f"Total entries: {len(data)}")
print("Sample keys:", list(data[0].keys()))
print("Sample entry 0:", data[0])

status_counts = Counter()
prize_raw = Counter()
usd_total_all = 0
usd_total_open = 0
usd_total_solved = 0
other_prizes_open = []
other_prizes_all = []
open_prize_problems = []
open_problems_by_tag = Counter()
open_prize_by_tag = defaultdict(lambda: [0, 0]) # count, usd
formalized_counts = Counter()
open_formalized = 0
open_prize_formalized = 0

for p in data:
    st = p.get("status", {})
    st_state = st.get("state", "unknown") if isinstance(st, dict) else str(st)
    status_counts[st_state] += 1
    
    fm = p.get("formalized", {})
    fm_state = fm.get("state", "no") if isinstance(fm, dict) else str(fm)
    formalized_counts[fm_state] += 1
    
    is_open = st_state in ("open", "falsifiable", "verifiable", "decidable")
    if is_open and fm_state == "yes":
        open_formalized += 1
        
    tags = p.get("tags", []) or []
    if is_open:
        for t in tags:
            open_problems_by_tag[t] += 1

    prz = p.get("prize", "no")
    if prz and str(prz).lower() != "no":
        s_prz = str(prz).strip()
        prize_raw[s_prz] += 1
        m = re.match(r"^\$(\d+(?:,\d+)*)$", s_prz)
        if m:
            val = int(m.group(1).replace(",", ""))
            usd_total_all += val
            if is_open:
                usd_total_open += val
                if fm_state == "yes":
                    open_prize_formalized += 1
                open_prize_problems.append((val, p.get("number"), st_state, fm_state, tags, s_prz))
                for t in tags:
                    open_prize_by_tag[t][0] += 1
                    open_prize_by_tag[t][1] += val
            else:
                usd_total_solved += val
        else:
            other_prizes_all.append((s_prz, p.get("number"), st_state, tags))
            if is_open:
                other_prizes_open.append((s_prz, p.get("number"), st_state, fm_state, tags))

print("\n--- STATUS BREAKDOWN ---")
for k, v in status_counts.most_common():
    print(f"  {k}: {v}")

print("\n--- FORMALIZED (LEAN) BREAKDOWN ---")
print("  All formalized:", dict(formalized_counts))
print(f"  Open & formalized in Lean: {open_formalized}")
print(f"  Open USD-prize & formalized in Lean: {open_prize_formalized}")

print("\n--- PRIZE POOL SUMMARY ---")
print(f"  Total problems with prizes: {sum(prize_raw.values())}")
print(f"  Raw prize strings: {dict(prize_raw.most_common())}")
print(f"  Total USD (all): ${usd_total_all:,}")
print(f"  Total USD (OPEN/active): ${usd_total_open:,} across {len(open_prize_problems)} problems")
print(f"  Total USD (solved/closed): ${usd_total_solved:,}")
print(f"  Non-standard/other currency prizes (all): {other_prizes_all}")
print(f"  Non-standard/other currency prizes (open): {other_prizes_open}")

print("\n--- TOP OPEN USD PRIZE PROBLEMS ---")
for val, num, st_state, fm_state, tags, s_prz in sorted(open_prize_problems, key=lambda x: (-x[0], int(x[1]) if str(x[1]).isdigit() else 99999))[:25]:
    print(f"  #{num}: {s_prz} | status={st_state} | lean={fm_state} | tags={tags}")

print("\n--- OPEN PRIZE PROBLEMS BY TAG ---")
for t, (cnt, tot) in sorted(open_prize_by_tag.items(), key=lambda x: (-x[1], -x[0])):
    print(f"  {t}: {cnt} problems (${tot:,})")

print("\n--- OPEN ALL PROBLEMS TOP TAGS ---")
for t, cnt in open_problems_by_tag.most_common(20):
    print(f"  {t}: {cnt}")
