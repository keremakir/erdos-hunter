/-
  Mathlib 4.36.0 & `google-deepmind/formal-conjectures` Definitional Bridges
  Zero `sorry`, zero `admit`, zero `native_decide`, targeted Mathlib imports only.

  Connects our standalone kernel-verified proofs (`Erdos848Proofs`, `Erdos835Proofs`,
  `Erdos552Proofs`) directly to standard Mathlib4 types (`Finset`, `Squarefree`,
  `Nat.choose`, `SimpleGraph`) and the exact statements in
  `google-deepmind/formal-conjectures`.
-/

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Erdos848Proofs
import Erdos835Proofs
import Erdos552Proofs

namespace MathlibBridges

-- ============================================================================
-- 1. ERDŐS #848 — EXACT `formal-conjectures` MATHLIB4 STATEMENT (`N ≤ 307`)
-- ============================================================================

/-- Exact definition from `FormalConjectures/ErdosProblems/848.lean`. -/
def NonSquarefreeProductProp (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬Squarefree (a * b + 1)

/-- Exact definition from `FormalConjectures/ErdosProblems/848.lean`. -/
def A₇ (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => n % 25 = 7)

/-- Exact definition from `FormalConjectures/ErdosProblems/848.lean`. -/
def Erdos848For (N : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.range N → NonSquarefreeProductProp A →
    A.card ≤ (A₇ N).card

/-- Equivalence between our first-principles `IsSquarefree` and Mathlib's `Squarefree`
    on positive natural numbers. -/
theorem isSquarefree_iff_mathlib {m : ℕ} (hm : 0 < m) :
    Erdos848Proofs.IsSquarefree m ↔ Squarefree m := by
  constructor
  · intro h x hx
    by_cases hx0 : x = 0
    · subst hx0
      rcases hx with ⟨k, hk⟩
      omega
    · by_cases hx1 : x = 1
      · subst hx1
        exact isUnit_one
      · have hx2 : 2 ≤ x := by omega
        have hmod : m % (x * x) = 0 := Nat.mod_eq_zero_of_dvd hx
        exact False.elim (h x hx2 hmod)
  · intro h d hd2 hmod
    have hdvd : d * d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    have hunit : IsUnit d := h d hdvd
    have hd1 : d = 1 := Nat.isUnit_iff.mp hunit
    omega

/-- Exact cardinality identity `(A₇ N).card = Erdos848Proofs.countA7 N` for all `N : ℕ`. -/
theorem card_A7_eq_countA7 (N : ℕ) : (A₇ N).card = Erdos848Proofs.countA7 N := by
  induction N with
  | zero =>
    simp [A₇, Erdos848Proofs.countA7]
  | succ n ih =>
    unfold A₇ at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hmod : n % 25 = 7
    · simp only [hmod, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp), ih]
      unfold Erdos848Proofs.countA7
      by_cases h1 : n ≤ 7 <;> by_cases h2 : n + 1 ≤ 7 <;> simp [h1, h2] <;> omega
    · simp only [hmod, ↓reduceIte, ih]
      unfold Erdos848Proofs.countA7
      by_cases h1 : n ≤ 7 <;> by_cases h2 : n + 1 ≤ 7 <;> simp [h1, h2] <;> omega

/-- **Exact `google-deepmind/formal-conjectures` Theorem (`erdos_848.variants.le_307`)**:
    For all `N ≤ 307` and every `A : Finset ℕ` with `A ⊆ Finset.range N` such that
    `a * b + 1` is never `Squarefree`, `A.card ≤ (A₇ N).card`. -/
theorem erdos_848_variants_le_307 (N : ℕ) (hN : N ≤ 307) : Erdos848For N := by
  intro A hsub hprop
  have h_nodup : A.toList.Nodup := A.nodup_toList
  have h_range : ∀ a, a ∈ A.toList → a < N := by
    intro a ha
    have haA : a ∈ A := (Finset.mem_toList).mp ha
    exact Finset.mem_range.mp (hsub haA)
  have h_prop' : ∀ a, a ∈ A.toList → ∀ b, b ∈ A.toList →
      ¬ Erdos848Proofs.IsSquarefree (a * b + 1) := by
    intro a ha b hb hsq
    have haA : a ∈ A := (Finset.mem_toList).mp ha
    have hbA : b ∈ A := (Finset.mem_toList).mp hb
    exact hprop a haA b hbA ((isSquarefree_iff_mathlib (Nat.succ_pos _)).mp hsq)
  have hlen := Erdos848Proofs.erdos848_universal_le_307 N hN A.toList h_nodup h_range h_prop'
  rw [Finset.length_toList] at hlen
  rw [card_A7_eq_countA7]
  exact hlen

-- ============================================================================
-- 2. ERDŐS #835 — `rfl` BRIDGE TO `formal-conjectures` & `Nat.choose`
-- ============================================================================

/-- Exact `johnsonBound` definition from `FormalConjectures/ErdosProblems/835.lean`. -/
def fcJohnsonBound : ℕ → ℕ → ℕ → ℕ
  | 0, _d, _w => 1
  | _n, _d, 0 => 1
  | n + 1, d, w + 1 => if 2 * (w + 1) < d then 1 else (n + 1) * fcJohnsonBound n d w / (w + 1)

/-- Definitional (`rfl`) equality between `Erdos835Proofs.johnsonBound` and
    `FormalConjectures/ErdosProblems/835.lean`'s `johnsonBound`. -/
theorem johnsonBound_eq_fc (n d w : ℕ) :
    Erdos835Proofs.johnsonBound n d w = fcJohnsonBound n d w := by
  induction n generalizing w with
  | zero =>
    cases w <;> rfl
  | succ n ih =>
    cases w with
    | zero => rfl
    | succ w =>
      simp only [Erdos835Proofs.johnsonBound, fcJohnsonBound, ih w]

/-- Exact equivalence between `Erdos835Proofs.choose` and Mathlib's `Nat.choose`. -/
theorem choose_eq_nat_choose (n k : ℕ) :
    Erdos835Proofs.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Erdos835Proofs.choose, ih k]
      have hmul : (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
        simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n k
      rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- Lifted Mathlib `Nat.choose` Steiner threshold for `k = 10` (`J(20, 10)`). -/
theorem erdos835_k10_nat_choose :
    fcJohnsonBound 20 4 10 = 16796 ∧ 11 * 16796 = Nat.choose 20 10 := by
  rw [← johnsonBound_eq_fc, ← choose_eq_nat_choose]
  exact Erdos835Proofs.erdos835_k10_steiner_threshold

/-- Lifted Mathlib `Nat.choose` Steiner threshold for `k = 12` (`J(24, 12)`). -/
theorem erdos835_k12_nat_choose :
    fcJohnsonBound 24 4 12 = 208012 ∧ 13 * 208012 = Nat.choose 24 12 := by
  rw [← johnsonBound_eq_fc, ← choose_eq_nat_choose]
  exact Erdos835Proofs.erdos835_k12_steiner_threshold

/-- Lifted Mathlib `Nat.choose` strict Johnson inequalities for composite `k + 1` (`k ∈ {11,13,14,15}`). -/
theorem erdos835_k11_nat_choose : 12 * fcJohnsonBound 22 4 11 < Nat.choose 22 11 := by
  rw [← johnsonBound_eq_fc, ← choose_eq_nat_choose]; exact Erdos835Proofs.erdos835_k11_arith

theorem erdos835_k13_nat_choose : 14 * fcJohnsonBound 26 4 13 < Nat.choose 26 13 := by
  rw [← johnsonBound_eq_fc, ← choose_eq_nat_choose]; exact Erdos835Proofs.erdos835_k13_arith

theorem erdos835_k14_nat_choose : 15 * fcJohnsonBound 28 4 14 < Nat.choose 28 14 := by
  rw [← johnsonBound_eq_fc, ← choose_eq_nat_choose]; exact Erdos835Proofs.erdos835_k14_arith

theorem erdos835_k15_nat_choose : 16 * fcJohnsonBound 30 4 15 < Nat.choose 30 15 := by
  rw [← johnsonBound_eq_fc, ← choose_eq_nat_choose]; exact Erdos835Proofs.erdos835_k15_arith

-- ============================================================================
-- 3. ERDŐS #552 — MATHLIB `SimpleGraph (Fin N)` BRIDGE
-- ============================================================================

/-- Convert any verified `Erdos552Proofs.SimpleGraph N` witness into a Mathlib
    `SimpleGraph (Fin N)`. -/
def toMathlibGraph {N : ℕ} (G : Erdos552Proofs.SimpleGraph N) : _root_.SimpleGraph (Fin N) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by rw [G.symm]; exact h⟩
  loopless := ⟨fun u h => by rw [G.loopless] at h; exact Bool.false_ne_true h⟩

/-- Every Erdős #552 lower-bound witness yields a genuine Mathlib `SimpleGraph (Fin N)`
    with no 4-cycle and no complement star `K_{1, n}`. -/
theorem erdos552_mathlib_witness {N n : ℕ}
    (h : ∃ G : Erdos552Proofs.SimpleGraph N,
      ¬ Erdos552Proofs.HasC4 G ∧ ¬ Erdos552Proofs.HasComplementStar G n) :
    ∃ G : _root_.SimpleGraph (Fin N),
      (¬ ∃ a b c d : Fin N,
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∧
      (¬ ∃ (v : Fin N) (leaves : Finset (Fin N)),
          leaves.card = n ∧ ∀ u ∈ leaves, u ≠ v ∧ ¬ G.Adj v u) := by
  rcases h with ⟨G, hnoC4, hnoStar⟩
  refine ⟨toMathlibGraph G, ?_, ?_⟩
  · intro hc4
    exact hnoC4 hc4
  · rintro ⟨v, leaves, hcard, hleaves⟩
    apply hnoStar
    refine ⟨v, leaves.toList, leaves.nodup_toList, ?_, ?_⟩
    · rw [Finset.length_toList]; exact hcard
    · intro u hu
      have hu' := (Finset.mem_toList).mp hu
      have ⟨hne, hnadj⟩ := hleaves u hu'
      refine ⟨hne, ?_⟩
      cases hval : G.adj v u
      · rfl
      · exact False.elim (hnadj hval)

/-- Example lifted Mathlib `SimpleGraph` Ramsey witness for `R(C_4, S_64) ≥ 73`. -/
theorem erdos552_n64_mathlib_witness :
    ∃ G : _root_.SimpleGraph (Fin 72),
      (¬ ∃ a b c d : Fin 72,
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∧
      (¬ ∃ (v : Fin 72) (leaves : Finset (Fin 72)),
          leaves.card = 64 ∧ ∀ u ∈ leaves, u ≠ v ∧ ¬ G.Adj v u) :=
  erdos552_mathlib_witness Erdos552Proofs.erdos552_n64_lower_bound

-- Verify strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):
#print axioms erdos_848_variants_le_307
#print axioms johnsonBound_eq_fc
#print axioms choose_eq_nat_choose
#print axioms erdos835_k10_nat_choose
#print axioms erdos835_k12_nat_choose
#print axioms erdos552_n64_mathlib_witness

end MathlibBridges
