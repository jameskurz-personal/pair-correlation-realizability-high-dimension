module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Hamming-Ball Coordinatewise Tilting, Spectral Upper Limit, and `C_5` Obstruction

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Kernel-verified finite-group and coding-theory theorems accompanying:
"Exact Unit-Step Pair Correlations in High Dimension and Fractional Clique Decompositions
from Small Overlaps" (Proposition 1.1(a), Corollary 2.1, Section 7.4, and Section 10.1).

1. **Corollary 2.1 (Full Coordinatewise-Tilting Overlap Proof on `F_2^m`):**
   - Exact Hamming weight, Hamming ball `B_m(R)`, ball volume `D = ∑_{j=0}^R C(m, j)`,
     and overlap `I(x) = |B_m(R) ∩ (B_m(R) + x)| / D` on `Fin m -> ZMod 2`.
   - Exact coordinatewise tilting sum `∑_{y in F_2^m} p^{|y|} = (1 + p)^m`.
   - Exact binomial mode lower bound `D * p^R >= (1 + p)^m / (m + 1)`.
   - Exact intersection coordinate factorization:
     `∑_{y in F_2^m} (sqrt p)^{|y| + |y + x|} = (1 + p)^{m - |x|} * (2 * sqrt p)^{|x|}`
     and `p^R * |B_m(R) ∩ (B_m(R) + x)| <= (1 + p)^{m - |x|} * (2 * sqrt p)^{|x|}`.
   - Exact overlap bound `I(x) <= (m + 1) * alpha^{|x|}`, exterior bound
     `eta_ext <= (m + 1) * alpha^{R + 1}`, core bound
     `eta_core <= (m + 1)^2 * (1 - theta * (1 - alpha))^m`, strict positivity
     `gamma_0(rho) = -log(1 - rho * (1 - alpha_rho)) > 0`, and strict weighted AM-GM
     `alpha_rho^rho < 1 - rho * (1 - alpha_rho)` for all `rho in (0, 1/2)`.

2. **Proposition 1.1(a) (Finite Spectral Upper Limit on Abelian Cayley Graphs):**
   - Exact formal definition `IsFracCliqueDecomp Γ B n w` of a fractional `K_n`-decomposition
     of `Cay(Γ, Γ \ B)` on any finite abelian group `Γ`.
   - Exact total weight `∑_S w(S) = |Γ| * (|Γ| - |B|) / (n * (n - 1))`.
   - Exact character spectral upper bound `n <= 1 + (U - 1) / B_hat(chi)` whenever
     `B_hat(chi) > 0`, and `n <= U` whenever a nontrivial character is constant `1` on `B`
     (disconnected forbidden graph `Cay(Γ, B \ {0})`).

3. **Section 10.1 (`C_5` Blow-Up Obstruction):**
   - Explicit forbidden set `c5Forbidden m ⊆ ZMod m × ZMod 5` with `D = 2m + 1`,
     exact `eta_core = (6m + 1) / (2m + 1)^2`, and exact `eta_ext = 2m / (2m + 1)` for `m >= 2`.
   - Expectation form of the integer quadratic obstruction `E[Z(Z - 1)] - 4 * E[Z] + 6 >= 0`.
   - Exact limiting `C_5` obstruction `(15/4) * c^2 - 10 * c + 6 < 0` on
     `((20 - 2 * sqrt 10) / 15, 1]`, attaining `-1/4` at `c = 1`.

**Scope boundary:** Theorems 1 and 2 (the high-dimensional Euclidean and finite-group ghost RSA /
iterative-filter / Poisson-martingale / isolated-edge matching construction) and Proposition 1.1(b)
(random subset construction in `F_2^k`) remain in the paper.
-/

@[expose] public section

namespace PhysicsRealizability.HammingAndCayley

open Finset
open scoped BigOperators

/-! ## 1. Corollary 2.1: Coordinatewise-Tilting Overlap Proof on `F_2^m` -/

/-- Hamming weight `|x|` of a binary vector `x : Fin m → ZMod 2`. -/
def hammingWeight {m : ℕ} (x : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card

/-- Binary Hamming ball `B_m(R) = {x ∈ F_2^m : |x| ≤ R}`. -/
def hammingBall (m R : ℕ) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter (fun x => hammingWeight x ≤ R)

/-- Volume `D = |B_m(R)|` of the binary Hamming ball. -/
def ballVol (m R : ℕ) : ℕ := (hammingBall m R).card

/-- Intersection size `|B_m(R) ∩ (B_m(R) + x)|` in `F_2^m`. -/
def overlapCount (m R : ℕ) (x : Fin m → ZMod 2) : ℕ :=
  (hammingBall m R ∩ (hammingBall m R).image (· + x)).card

/-- Normalized overlap `I(x) = |B_m(R) ∩ (B_m(R) + x)| / |B_m(R)|`. -/
noncomputable def hammingOverlap (m R : ℕ) (x : Fin m → ZMod 2) : ℝ :=
  (overlapCount m R x : ℝ) / (ballVol m R : ℝ)

/-- Every element of `ZMod 2` is `0` or `1`. -/
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Characteristic-2 addition in `ZMod 2`: `a + a = 0`. -/
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- Explicit two-term sum over `ZMod 2`. -/
private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Complement cardinality identity for `Finset.filter`. -/
private lemma card_filter_add_card_filter_not_eq {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1
  ext a
  simp only [mem_union, mem_filter]
  tauto

/-- Characterization of the shifted Hamming ball intersection in `F_2^m` (where `-x = x`). -/
theorem overlapCount_eq_filter_card (m R : ℕ) (x : Fin m → ZMod 2) :
    overlapCount m R x =
      (Finset.univ.filter (fun y : Fin m → ZMod 2 =>
        hammingWeight y ≤ R ∧ hammingWeight (y + x) ≤ R)).card := by
  unfold overlapCount hammingBall
  congr 1
  ext y
  simp only [mem_inter, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    refine ⟨hy, ?_⟩
    have hadd : z + x + x = z := by
      ext i
      simp [Pi.add_apply, add_assoc, zmod2_add_self]
    rw [hadd]
    exact hz
  · rintro ⟨hy, hyx⟩
    refine ⟨hy, y + x, hyx, ?_⟩
    ext i
    simp [Pi.add_apply, add_assoc, zmod2_add_self]

/-- Exact number of vectors in `F_2^m` of Hamming weight `k` equals `C(m, k)`. -/
theorem card_weight_eq_choose (m k : ℕ) :
    (Finset.univ.filter (fun y : Fin m → ZMod 2 => hammingWeight y = k)).card = m.choose k := by
  have hbij : (Finset.univ.filter (fun y : Fin m → ZMod 2 => hammingWeight y = k)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
    refine Finset.card_bij
      (fun y _ => Finset.univ.filter (fun i : Fin m => y i ≠ 0))
      (fun y hy => ?_)
      (fun y₁ _ y₂ _ h => ?_)
      (fun S hS => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hy
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hy⟩
    · ext i
      have hiff : (y₁ i ≠ 0) ↔ (y₂ i ≠ 0) := by
        have hmem := Finset.ext_iff.mp h i
        simpa [mem_filter, mem_univ] using hmem
      rcases zmod2_eq_zero_or_one (y₁ i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (y₂ i) with h2 | h2 <;>
        simp_all
    · refine ⟨fun i => if i ∈ S then 1 else 0, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        unfold hammingWeight
        have hS' := Finset.mem_powersetCard.mp hS
        have hfilt : Finset.univ.filter (fun i : Fin m => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
          ext i
          by_cases hi : i ∈ S <;> simp [hi]
        rw [hfilt, hS'.2]
      · ext i
        by_cases hi : i ∈ S <;> simp [hi]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact Hamming ball volume `|B_m(R)| = ∑_{j=0}^R C(m, j)`. -/
theorem ballVol_eq_sum_choose (m R : ℕ) :
    ballVol m R = ∑ j ∈ Finset.range (R + 1), m.choose j := by
  unfold ballVol hammingBall
  have hpart : Finset.univ.filter (fun x : Fin m → ZMod 2 => hammingWeight x ≤ R) =
      (Finset.range (R + 1)).biUnion
        (fun j => Finset.univ.filter (fun x : Fin m → ZMod 2 => hammingWeight x = j)) := by
    ext x
    simp
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => card_weight_eq_choose m j
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [mem_filter, mem_univ, true_and] at hxi hxj
    exact hij (hxi.symm.trans hxj)

/-- Positivity of `ballVol m R`. -/
theorem ballVol_pos (m R : ℕ) : 0 < ballVol m R := by
  rw [ballVol_eq_sum_choose]
  have h0 : 0 ∈ Finset.range (R + 1) := Finset.mem_range.mpr (Nat.succ_pos R)
  have hge : m.choose 0 ≤ ∑ j ∈ Finset.range (R + 1), m.choose j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  simp only [Nat.choose_zero_right] at hge
  omega

/-- Exact coordinatewise tilting sum `∑_{y ∈ F_2^m} p^{|y|} = (1 + p)^m`. -/
theorem sum_p_pow_hammingWeight (m : ℕ) (p : ℝ) :
    ∑ y : Fin m → ZMod 2, p ^ hammingWeight y = (1 + p) ^ m := by
  have hprod : ∀ y : Fin m → ZMod 2,
      p ^ hammingWeight y = ∏ i : Fin m, (if y i = 0 then (1 : ℝ) else p) := by
    intro y
    unfold hammingWeight
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 2) => if b = 0 then (1 : ℝ) else p)]
  simp [sum_zmod2]

/-- Exact binomial mode lower bound from Corollary 2.1:
    for `0 < R` and `2 * R < m`, with `theta = R / m` and `p = theta / (1 - theta)`,
    `D * p^R >= (1 + p)^m / (m + 1)`. -/
theorem binomial_mode_lower_bound {m R : ℕ} (hR : 0 < R) (hRm : 2 * R < m) :
    let θ : ℝ := (R : ℝ) / m
    let p : ℝ := θ / (1 - θ)
    (1 + p) ^ m / (m + 1 : ℝ) ≤ (ballVol m R : ℝ) * p ^ R := by
  intro θ p
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hRm_pos : (0 : ℝ) < (m - R : ℕ) := by exact_mod_cast (by omega : 0 < m - R)
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one hm_pos]
    exact_mod_cast (by omega : R < m)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have h1θ_eq : 1 - θ = ((m - R : ℕ) : ℝ) / m := by
    dsimp only [θ]
    rw [Nat.cast_sub (by omega : R ≤ m)]
    field_simp [ne_of_gt hm_pos]
  have hp_eq : p = (R : ℝ) / ((m - R : ℕ) : ℝ) := by
    dsimp only [p]
    rw [h1θ_eq]
    dsimp only [θ]
    field_simp [ne_of_gt hm_pos, ne_of_gt hRm_pos]
  have hp_pos : 0 < p := by
    rw [hp_eq]
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
    positivity
  let q : ℕ → ℝ := fun k => (m.choose k : ℝ) * p ^ k
  have hstep_up : ∀ k : ℕ, k < R → q k ≤ q (k + 1) := by
    intro k hk
    dsimp only [q]
    have hch : ((m.choose (k + 1) : ℝ) * (k + 1 : ℝ)) = (m.choose k : ℝ) * (m - k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq m k
      have hcast : ((m.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((m.choose k * (m - k) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : k ≤ m)] at hcast
      linarith
    have hk1_pos : (0 : ℝ) < k + 1 := by positivity
    rw [pow_succ, ← mul_assoc]
    have hratio : 1 ≤ ((m - k : ℝ) / (k + 1 : ℝ)) * p := by
      rw [hp_eq]
      have h1 : (k + 1 : ℝ) * ((m - R : ℕ) : ℝ) ≤ (m - k : ℝ) * (R : ℝ) := by
        rw [Nat.cast_sub (by omega : R ≤ m)]
        have hkR : (k + 1 : ℝ) ≤ R := by exact_mod_cast hk
        nlinarith
      rw [div_mul_div_comm, one_le_div (mul_pos hk1_pos hRm_pos)]
      exact h1
    have hq_eq : (m.choose (k + 1) : ℝ) * p ^ k * p =
        ((m.choose k : ℝ) * p ^ k) * (((m - k : ℝ) / (k + 1 : ℝ)) * p) := by
      have hch' : (m.choose (k + 1) : ℝ) = (m.choose k : ℝ) * ((m - k : ℝ) / (k + 1 : ℝ)) := by
        rw [eq_comm, mul_div_assoc', div_eq_iff (ne_of_gt hk1_pos)]
        linarith
      rw [hch']
      ring
    rw [hq_eq]
    exact le_mul_of_one_le_right (by positivity) hratio
  have hstep_dn : ∀ k : ℕ, R ≤ k → k < m → q (k + 1) ≤ q k := by
    intro k hRk hkm
    dsimp only [q]
    have hch : ((m.choose (k + 1) : ℝ) * (k + 1 : ℝ)) = (m.choose k : ℝ) * (m - k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq m k
      have hcast : ((m.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((m.choose k * (m - k) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : k ≤ m)] at hcast
      linarith
    have hk1_pos : (0 : ℝ) < k + 1 := by positivity
    rw [pow_succ, ← mul_assoc]
    have hratio : ((m - k : ℝ) / (k + 1 : ℝ)) * p ≤ 1 := by
      rw [hp_eq]
      have h1 : (m - k : ℝ) * (R : ℝ) ≤ (k + 1 : ℝ) * ((m - R : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : R ≤ m)]
        have hRk' : (R : ℝ) ≤ k := by exact_mod_cast hRk
        have hRle : (R : ℝ) ≤ m := by exact_mod_cast (by omega : R ≤ m)
        nlinarith
      rw [div_mul_div_comm, div_le_one (mul_pos hk1_pos hRm_pos)]
      exact h1
    have hq_eq : (m.choose (k + 1) : ℝ) * p ^ k * p =
        ((m.choose k : ℝ) * p ^ k) * (((m - k : ℝ) / (k + 1 : ℝ)) * p) := by
      have hch' : (m.choose (k + 1) : ℝ) = (m.choose k : ℝ) * ((m - k : ℝ) / (k + 1 : ℝ)) := by
        rw [eq_comm, mul_div_assoc', div_eq_iff (ne_of_gt hk1_pos)]
        linarith
      rw [hch']
      ring
    rw [hq_eq]
    exact mul_le_of_le_one_right (by positivity) hratio
  have hup_iter : ∀ k d : ℕ, k + d ≤ R → q k ≤ q (k + d) := by
    intro k d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hstep_up (k + d) (by omega)
      rw [show k + (d + 1) = k + d + 1 by omega]
      linarith
  have hdn_iter : ∀ d : ℕ, R + d ≤ m → q (R + d) ≤ q R := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hstep_dn (R + d) (by omega) (by omega)
      rw [show R + (d + 1) = R + d + 1 by omega]
      linarith
  have hq_le_R : ∀ k ∈ Finset.range (m + 1), q k ≤ q R := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hle : k ≤ R
    · have h := hup_iter k (R - k) (by omega)
      rwa [Nat.add_sub_of_le hle] at h
    · have hRk : R ≤ k := Nat.le_of_not_le hle
      have h := hdn_iter (k - R) (by omega)
      rwa [Nat.add_sub_of_le hRk] at h
  have hsum : (1 + p) ^ m = ∑ k ∈ Finset.range (m + 1), q k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [q]
    ring
  have hsum_le : (1 + p) ^ m ≤ (m + 1 : ℝ) * q R := by
    rw [hsum]
    calc ∑ k ∈ Finset.range (m + 1), q k
        ≤ ∑ _k ∈ Finset.range (m + 1), q R := Finset.sum_le_sum hq_le_R
      _ = (m + 1 : ℝ) * q R := by simp [Finset.sum_const, nsmul_eq_mul]
  have hchoose_le_D : (m.choose R : ℝ) ≤ (ballVol m R : ℝ) := by
    rw [ballVol_eq_sum_choose]
    exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self R))
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hpR_pos : 0 < p ^ R := pow_pos hp_pos R
  rw [div_le_iff₀ hm1_pos]
  calc (1 + p) ^ m
      ≤ (m + 1 : ℝ) * q R := hsum_le
    _ = q R * (m + 1 : ℝ) := by ring
    _ ≤ ((ballVol m R : ℝ) * p ^ R) * (m + 1 : ℝ) := by
        dsimp only [q]
        have hstep : (m.choose R : ℝ) * p ^ R ≤ (ballVol m R : ℝ) * p ^ R :=
          mul_le_mul_of_nonneg_right hchoose_le_D hpR_pos.le
        exact mul_le_mul_of_nonneg_right hstep hm1_pos.le

/-- Exact coordinatewise factorization of the tilted overlap sum in `F_2^m`:
    `∑_{y ∈ F_2^m} (sqrt p)^{|y| + |y + x|} = (1 + p)^{m - |x|} * (2 * sqrt p)^{|x|}`. -/
theorem sum_sqrt_tilted_factorization (m : ℕ) (x : Fin m → ZMod 2) {p : ℝ} (hp : 0 ≤ p) :
    ∑ y : Fin m → ZMod 2, (Real.sqrt p) ^ (hammingWeight y + hammingWeight (y + x)) =
      (1 + p) ^ (m - hammingWeight x) * (2 * Real.sqrt p) ^ hammingWeight x := by
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have hterm : ∀ y : Fin m → ZMod 2,
      (Real.sqrt p) ^ (hammingWeight y + hammingWeight (y + x)) =
        ∏ i : Fin m, (if x i = 0 then (if y i = 0 then (1 : ℝ) else p) else Real.sqrt p) := by
    intro y
    have hsplit : ∀ z : Fin m → ZMod 2,
        (Real.sqrt p) ^ hammingWeight z = ∏ i : Fin m, (if z i = 0 then (1 : ℝ) else Real.sqrt p) := by
      intro z
      unfold hammingWeight
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [pow_add, hsplit y, hsplit (y + x), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (y i) with hy | hy
    · simp [hx, hy]
    · simp only [hx, hy, Pi.add_apply, add_zero, one_ne_zero, ↓reduceIte]
      linarith [sq (Real.sqrt p), hsq]
    · simp [hx, hy]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hx, hy, Pi.add_apply, h11]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (b : ZMod 2) =>
    if x i = 0 then (if b = 0 then (1 : ℝ) else p) else Real.sqrt p)]
  have hcoord : ∀ i : Fin m,
      (∑ b : ZMod 2, if x i = 0 then (if b = 0 then (1 : ℝ) else p) else Real.sqrt p) =
        if x i = 0 then 1 + p else 2 * Real.sqrt p := by
    intro i
    rw [sum_zmod2]
    by_cases hx : x i = 0
    · simp [hx]
    · simp [hx]; ring
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard_zero : (Finset.univ.filter (fun i : Fin m => x i = 0)).card = m - hammingWeight x := by
    unfold hammingWeight
    have hcomp := card_filter_add_card_filter_not_eq (Finset.univ : Finset (Fin m))
      (fun i : Fin m => x i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hcomp
    have hne_eq : (Finset.univ.filter (fun i : Fin m => ¬ x i = 0)).card =
        (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card := rfl
    omega
  rw [hcard_zero]
  rfl

/-- Algebraic identity relating `(1 + p)^{m - w} * (2 * sqrt p)^w` to `(1 + p)^m * alpha^w`. -/
theorem alpha_tilting_identity {m R w : ℕ} (hR : 0 < R) (hRm : 2 * R < m) (hw : w ≤ m) :
    let θ : ℝ := (R : ℝ) / m
    let p : ℝ := θ / (1 - θ)
    let α : ℝ := 2 * Real.sqrt (θ * (1 - θ))
    (1 + p) ^ (m - w) * (2 * Real.sqrt p) ^ w = (1 + p) ^ m * α ^ w := by
  intro θ p α
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < θ := div_pos (by exact_mod_cast hR) hm_pos
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one hm_pos]
    exact_mod_cast (by omega : R < m)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have h1p_eq : 1 + p = (1 - θ)⁻¹ := by
    dsimp only [p]
    field_simp [ne_of_gt h1θ_pos]
    ring
  have hratio : 2 * Real.sqrt p = (1 + p) * α := by
    dsimp only [p, α]
    rw [h1p_eq, Real.sqrt_div hθ_pos.le, Real.sqrt_mul hθ_pos.le]
    have hsq : Real.sqrt (1 - θ) * Real.sqrt (1 - θ) = 1 - θ := Real.mul_self_sqrt h1θ_pos.le
    have hne : Real.sqrt (1 - θ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1θ_pos)
    field_simp [hne, ne_of_gt h1θ_pos]
    nlinarith [hsq]
  rw [hratio, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hw]

/-- Exact intersection tilting upper bound from Corollary 2.1:
    `p^R * |B_m(R) ∩ (B_m(R) + x)| <= (1 + p)^{m - |x|} * (2 * sqrt p)^{|x|}`. -/
theorem sum_intersection_tilted_le {m R : ℕ} (x : Fin m → ZMod 2)
    (hR : 0 < R) (hRm : 2 * R < m) :
    let θ : ℝ := (R : ℝ) / m
    let p : ℝ := θ / (1 - θ)
    p ^ R * (overlapCount m R x : ℝ) ≤
      (1 + p) ^ (m - hammingWeight x) * (2 * Real.sqrt p) ^ hammingWeight x := by
  intro θ p
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < θ := div_pos (by exact_mod_cast hR) hm_pos
  have hθ_half : θ < 1 / 2 := by
    dsimp only [θ]
    rw [div_lt_div_iff₀ hm_pos (by norm_num)]
    have : (2 * R : ℝ) < m := by exact_mod_cast hRm
    linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hp_pos : 0 < p := div_pos hθ_pos h1θ_pos
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one h1θ_pos]
    linarith
  have hsp_le1 : Real.sqrt p ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hp_le1
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hpR : p ^ R = (Real.sqrt p) ^ (2 * R) := by
    rw [pow_mul, Real.sq_sqrt hp_pos.le]
  rw [overlapCount_eq_filter_card, ← sum_sqrt_tilted_factorization m x hp_pos.le]
  set S := Finset.univ.filter (fun y : Fin m → ZMod 2 =>
    hammingWeight y ≤ R ∧ hammingWeight (y + x) ≤ R)
  calc p ^ R * (S.card : ℝ)
      = ∑ _y ∈ S, p ^ R := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ S, (Real.sqrt p) ^ (hammingWeight y + hammingWeight (y + x)) := by
        refine Finset.sum_le_sum fun y hy => ?_
        simp only [S, mem_filter, mem_univ, true_and] at hy
        rw [hpR]
        exact pow_le_pow_of_le_one hsp_pos.le hsp_le1 (by omega)
    _ ≤ ∑ y : Fin m → ZMod 2, (Real.sqrt p) ^ (hammingWeight y + hammingWeight (y + x)) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun y => pow_nonneg hsp_pos.le _

/-- Pointwise Hamming overlap bound from Corollary 2.1: `I(x) <= (m + 1) * alpha^{|x|}`. -/
theorem hammingOverlap_le {m R : ℕ} (x : Fin m → ZMod 2)
    (hR : 0 < R) (hRm : 2 * R < m) :
    let θ : ℝ := (R : ℝ) / m
    let α : ℝ := 2 * Real.sqrt (θ * (1 - θ))
    hammingOverlap m R x ≤ (m + 1 : ℝ) * α ^ hammingWeight x := by
  intro θ α
  let p : ℝ := θ / (1 - θ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < θ := div_pos (by exact_mod_cast hR) hm_pos
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one hm_pos]
    exact_mod_cast (by omega : R < m)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hp_pos : 0 < p := div_pos hθ_pos h1θ_pos
  have hD_pos : (0 : ℝ) < ballVol m R := by exact_mod_cast ballVol_pos m R
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hw : hammingWeight x ≤ m := by
    unfold hammingWeight
    calc (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have hmode := binomial_mode_lower_bound hR hRm
  have hint := sum_intersection_tilted_le x hR hRm
  have hid := alpha_tilting_identity hR hRm hw
  dsimp only at hmode hint hid
  have hnum : p ^ R * (overlapCount m R x : ℝ) ≤ (1 + p) ^ m * α ^ hammingWeight x := by
    linarith
  have hden : (1 + p) ^ m ≤ (m + 1 : ℝ) * ((ballVol m R : ℝ) * p ^ R) := by
    have h1 := (div_le_iff₀ hm1_pos).mp hmode
    linarith
  have hpR_pos : 0 < p ^ R := pow_pos hp_pos R
  have hα_nn : 0 ≤ α ^ hammingWeight x := by positivity
  unfold hammingOverlap
  rw [div_le_iff₀ hD_pos]
  have hmul : p ^ R * (overlapCount m R x : ℝ) ≤
      p ^ R * ((m + 1 : ℝ) * α ^ hammingWeight x * (ballVol m R : ℝ)) := by
    calc p ^ R * (overlapCount m R x : ℝ)
        ≤ (1 + p) ^ m * α ^ hammingWeight x := hnum
      _ ≤ ((m + 1 : ℝ) * ((ballVol m R : ℝ) * p ^ R)) * α ^ hammingWeight x :=
          mul_le_mul_of_nonneg_right hden hα_nn
      _ = p ^ R * ((m + 1 : ℝ) * α ^ hammingWeight x * (ballVol m R : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul hpR_pos

/-- Exterior Hamming overlap bound from Corollary 2.1:
    for every `x ∉ B_m(R)`, `I(x) <= (m + 1) * alpha^{R + 1}`. -/
theorem hamming_eta_ext_le {m R : ℕ} (x : Fin m → ZMod 2)
    (hR : 0 < R) (hRm : 2 * R < m) (hx : x ∉ hammingBall m R) :
    let θ : ℝ := (R : ℝ) / m
    let α : ℝ := 2 * Real.sqrt (θ * (1 - θ))
    hammingOverlap m R x ≤ (m + 1 : ℝ) * α ^ (R + 1) := by
  intro θ α
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < θ := div_pos (by exact_mod_cast hR) hm_pos
  have hθ_half : θ < 1 / 2 := by
    dsimp only [θ]
    rw [div_lt_div_iff₀ hm_pos (by norm_num)]
    have : (2 * R : ℝ) < m := by exact_mod_cast hRm
    linarith
  have hα_nn : 0 ≤ α := by positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    have h4 : 4 * (θ * (1 - θ)) ≤ 1 := by nlinarith [sq_nonneg (2 * θ - 1)]
    have hsq : Real.sqrt (θ * (1 - θ)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  have hwx : R + 1 ≤ hammingWeight x := by
    simp only [hammingBall, mem_filter, mem_univ, true_and, not_le] at hx
    omega
  have h1 := hammingOverlap_le x hR hRm
  dsimp only at h1
  have h2 : α ^ hammingWeight x ≤ α ^ (R + 1) := pow_le_pow_of_le_one hα_nn hα_le1 hwx
  have hm1_nn : (0 : ℝ) ≤ m + 1 := by positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hm1_nn)

/-- Core Hamming overlap bound from Corollary 2.1:
    `eta_core = (1 / D) * ∑_{x ∈ B_m(R)} I(x) <= (m + 1)^2 * (1 - theta * (1 - alpha))^m`. -/
theorem hamming_eta_core_le {m R : ℕ} (hR : 0 < R) (hRm : 2 * R < m) :
    let θ : ℝ := (R : ℝ) / m
    let α : ℝ := 2 * Real.sqrt (θ * (1 - θ))
    (1 / (ballVol m R : ℝ)) * ∑ x ∈ hammingBall m R, hammingOverlap m R x ≤
      (m + 1 : ℝ) ^ 2 * (1 - θ * (1 - α)) ^ m := by
  intro θ α
  let p : ℝ := θ / (1 - θ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < θ := div_pos (by exact_mod_cast hR) hm_pos
  have hθ_half : θ < 1 / 2 := by
    dsimp only [θ]
    rw [div_lt_div_iff₀ hm_pos (by norm_num)]
    have : (2 * R : ℝ) < m := by exact_mod_cast hRm
    linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hp_pos : 0 < p := div_pos hθ_pos h1θ_pos
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one h1θ_pos]
    linarith
  have hα_nn : 0 ≤ α := by positivity
  have hαp_nn : 0 ≤ α * p := mul_nonneg hα_nn hp_pos.le
  have hD_pos : (0 : ℝ) < ballVol m R := by exact_mod_cast ballVol_pos m R
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hpR_pos : 0 < p ^ R := pow_pos hp_pos R
  have h1p_pos : 0 < 1 + p := by linarith
  have hsum1 : ∑ x ∈ hammingBall m R, hammingOverlap m R x ≤
      (m + 1 : ℝ) * ((1 + α * p) ^ m / p ^ R) := by
    have hpt : ∀ x ∈ hammingBall m R,
        hammingOverlap m R x ≤ (m + 1 : ℝ) * ((α * p) ^ hammingWeight x / p ^ R) := by
      intro x hx
      simp only [hammingBall, mem_filter, mem_univ, true_and] at hx
      have h1 := hammingOverlap_le x hR hRm
      dsimp only at h1
      have hp_ge : 1 ≤ p ^ hammingWeight x / p ^ R := by
        rw [one_le_div hpR_pos]
        exact pow_le_pow_of_le_one hp_pos.le hp_le1 hx
      calc hammingOverlap m R x
          ≤ (m + 1 : ℝ) * α ^ hammingWeight x := h1
        _ ≤ (m + 1 : ℝ) * (α ^ hammingWeight x * (p ^ hammingWeight x / p ^ R)) := by
            gcongr
            exact le_mul_of_one_le_right (pow_nonneg hα_nn _) hp_ge
        _ = (m + 1 : ℝ) * ((α * p) ^ hammingWeight x / p ^ R) := by
            rw [mul_pow]
            ring
    calc ∑ x ∈ hammingBall m R, hammingOverlap m R x
        ≤ ∑ x ∈ hammingBall m R, (m + 1 : ℝ) * ((α * p) ^ hammingWeight x / p ^ R) :=
          Finset.sum_le_sum hpt
      _ = (m + 1 : ℝ) * ((∑ x ∈ hammingBall m R, (α * p) ^ hammingWeight x) / p ^ R) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ (m + 1 : ℝ) * ((∑ x : Fin m → ZMod 2, (α * p) ^ hammingWeight x) / p ^ R) := by
          gcongr
          exact Finset.subset_univ _
      _ = (m + 1 : ℝ) * ((1 + α * p) ^ m / p ^ R) := by
          rw [sum_p_pow_hammingWeight]
  have hmode := binomial_mode_lower_bound hR hRm
  dsimp only at hmode
  have hratio : (1 + α * p) / (1 + p) = 1 - θ * (1 - α) := by
    dsimp only [p]
    field_simp [ne_of_gt h1θ_pos]
    ring
  have hpow : (1 + α * p) ^ m / (1 + p) ^ m = (1 - θ * (1 - α)) ^ m := by
    rw [← div_pow, hratio]
  have hdiv_bound : (1 / (ballVol m R : ℝ)) * ((1 + α * p) ^ m / p ^ R) ≤
      (m + 1 : ℝ) * (1 - θ * (1 - α)) ^ m := by
    have hnum_nn : 0 ≤ (1 + α * p) ^ m := by positivity
    have h1pm_pos : 0 < (1 + p) ^ m := pow_pos h1p_pos m
    calc (1 / (ballVol m R : ℝ)) * ((1 + α * p) ^ m / p ^ R)
        = (1 + α * p) ^ m / ((ballVol m R : ℝ) * p ^ R) := by ring
      _ ≤ (1 + α * p) ^ m / ((1 + p) ^ m / (m + 1 : ℝ)) :=
          div_le_div_of_nonneg_left hnum_nn (div_pos h1pm_pos hm1_pos) hmode
      _ = (m + 1 : ℝ) * ((1 + α * p) ^ m / (1 + p) ^ m) := by
          field_simp [ne_of_gt h1pm_pos, ne_of_gt hm1_pos]
      _ = (m + 1 : ℝ) * (1 - θ * (1 - α)) ^ m := by rw [hpow]
  calc (1 / (ballVol m R : ℝ)) * ∑ x ∈ hammingBall m R, hammingOverlap m R x
      ≤ (1 / (ballVol m R : ℝ)) * ((m + 1 : ℝ) * ((1 + α * p) ^ m / p ^ R)) :=
        mul_le_mul_of_nonneg_left hsum1 (by positivity)
    _ = (m + 1 : ℝ) * ((1 / (ballVol m R : ℝ)) * ((1 + α * p) ^ m / p ^ R)) := by ring
    _ ≤ (m + 1 : ℝ) * ((m + 1 : ℝ) * (1 - θ * (1 - α)) ^ m) :=
        mul_le_mul_of_nonneg_left hdiv_bound hm1_pos.le
    _ = (m + 1 : ℝ) ^ 2 * (1 - θ * (1 - α)) ^ m := by ring

/-- Strict positivity of the Corollary 2.1 exponent `gamma_0(rho) = -log(1 - rho * (1 - alpha_rho)) > 0`
    for every `rho ∈ (0, 1/2)`. -/
theorem gamma0_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    0 < -Real.log (1 - ρ * (1 - 2 * Real.sqrt (ρ * (1 - ρ)))) := by
  have h4 : 4 * (ρ * (1 - ρ)) < 1 := by
    have : 0 < (1 - 2 * ρ) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hα_lt1 : 2 * Real.sqrt (ρ * (1 - ρ)) < 1 := by
    have hsq : Real.sqrt (ρ * (1 - ρ)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  have hα_pos : 0 < 2 * Real.sqrt (ρ * (1 - ρ)) := by
    have : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
    positivity
  have hbase_lt1 : 1 - ρ * (1 - 2 * Real.sqrt (ρ * (1 - ρ))) < 1 := by nlinarith
  have hbase_pos : 0 < 1 - ρ * (1 - 2 * Real.sqrt (ρ * (1 - ρ))) := by nlinarith
  have hlog_neg : Real.log (1 - ρ * (1 - 2 * Real.sqrt (ρ * (1 - ρ)))) < 0 :=
    Real.log_neg hbase_pos hbase_lt1
  linarith

/-- Strict weighted AM-GM comparison from Section 7.4: for every `rho ∈ (0, 1/2)`,
    `alpha_rho^rho < 1 - rho * (1 - alpha_rho)`. -/
theorem alpha_rho_pow_lt_base {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    let α := 2 * Real.sqrt (ρ * (1 - ρ))
    α ^ ρ < 1 - ρ * (1 - α) := by
  intro α
  have h4 : 4 * (ρ * (1 - ρ)) < 1 := by
    have : 0 < (1 - 2 * ρ) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hα_lt1 : α < 1 := by
    dsimp only [α]
    have hsq : Real.sqrt (ρ * (1 - ρ)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  have hα_pos : 0 < α := by
    dsimp only [α]
    have : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
    positivity
  set M : ℝ := 1 - ρ * (1 - α)
  have hM_gt_α : α < M := by
    dsimp only [M]
    nlinarith
  have hM_lt_1 : M < 1 := by
    dsimp only [M]
    nlinarith
  have hM_pos : 0 < M := lt_trans hα_pos hM_gt_α
  have h1 : Real.log (α / M) < α / M - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hα_pos hM_pos) (ne_of_lt ((div_lt_one hM_pos).mpr hM_gt_α))
  have h2 : Real.log (1 / M) < 1 / M - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos one_pos hM_pos) (ne_of_gt ((one_lt_div hM_pos).mpr hM_lt_1))
  have hcomb : ρ * Real.log (α / M) + (1 - ρ) * Real.log (1 / M) <
      ρ * (α / M - 1) + (1 - ρ) * (1 / M - 1) := by
    have h1ρ : 0 < 1 - ρ := by linarith
    nlinarith
  have hrhs0 : ρ * (α / M - 1) + (1 - ρ) * (1 / M - 1) = 0 := by
    have hMeq : ρ * α + (1 - ρ) = M := by dsimp only [M]; ring
    field_simp [ne_of_gt hM_pos]
    linarith
  have hlhs_eq : ρ * Real.log (α / M) + (1 - ρ) * Real.log (1 / M) =
      ρ * Real.log α - Real.log M := by
    rw [Real.log_div hα_pos.ne' hM_pos.ne', Real.log_div one_ne_zero hM_pos.ne', Real.log_one]
    ring
  have hlog_lt : ρ * Real.log α < Real.log M := by linarith
  have hexp_lt : Real.exp (ρ * Real.log α) < Real.exp (Real.log M) :=
    Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log hM_pos] at hexp_lt
  rw [Real.rpow_def_of_pos hα_pos, mul_comm]
  exact hexp_lt

/-! ## 2. Proposition 1.1(a): Finite Spectral Upper Limit on Abelian Cayley Graphs -/

/-- A fractional `K_n`-decomposition of the allowed Cayley graph `Cay(Γ, Γ \ B)`:
    nonnegative weights on `n`-cliques of `Cay(Γ, Γ \ B)` summing to `1` on every allowed edge. -/
structure IsFracCliqueDecomp {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (B : Finset Γ) (n : ℕ) (w : Finset Γ → ℝ) : Prop where
  nonneg : ∀ S : Finset Γ, 0 ≤ w S
  supported : ∀ S : Finset Γ, w S ≠ 0 →
    S.card = n ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x - y ∉ B
  edge_cover : ∀ x y : Γ, x - y ∉ B →
    ∑ S ∈ Finset.univ.filter (fun S : Finset Γ => x ∈ S ∧ y ∈ S), w S = 1

/-- Total weight of a fractional `K_n`-decomposition of `Cay(Γ, Γ \ B)` equals
    `|Γ| * (|Γ| - |B|) / (n * (n - 1))`. -/
theorem fracCliqueDecomp_total_weight {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {B : Finset Γ} {n : ℕ} {w : Finset Γ → ℝ}
    (h0B : (0 : Γ) ∈ B) (hn : 2 ≤ n) (hdecomp : IsFracCliqueDecomp B n w) :
    (n : ℝ) * ((n : ℝ) - 1) * (∑ S : Finset Γ, w S) =
      (Fintype.card Γ : ℝ) * ((Fintype.card Γ : ℝ) - (B.card : ℝ)) := by
  have hlhs : ∑ x : Γ, ∑ y ∈ Finset.univ.filter (fun y : Γ => x - y ∉ B),
      (∑ S ∈ Finset.univ.filter (fun S : Finset Γ => x ∈ S ∧ y ∈ S), w S) =
      (Fintype.card Γ : ℝ) * ((Fintype.card Γ : ℝ) - (B.card : ℝ)) := by
    have hinner : ∀ x : Γ,
        ∑ y ∈ Finset.univ.filter (fun y : Γ => x - y ∉ B),
          (∑ S ∈ Finset.univ.filter (fun S : Finset Γ => x ∈ S ∧ y ∈ S), w S) =
        (Fintype.card Γ : ℝ) - (B.card : ℝ) := by
      intro x
      have h1 : ∀ y ∈ Finset.univ.filter (fun y : Γ => x - y ∉ B),
          (∑ S ∈ Finset.univ.filter (fun S : Finset Γ => x ∈ S ∧ y ∈ S), w S) = 1 :=
        fun y hy => hdecomp.edge_cover x y (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_in : (Finset.univ.filter (fun y : Γ => x - y ∈ B)).card = B.card := by
        refine Finset.card_bij (fun y _ => x - y)
          (fun y hy => (Finset.mem_filter.mp hy).2)
          (fun y₁ _ y₂ _ h => by exact sub_right_injective h)
          (fun b hb => ⟨x - b, by simp [hb], by abel⟩)
      have hcomp := card_filter_add_card_filter_not_eq (Finset.univ : Finset Γ)
        (fun y : Γ => x - y ∈ B)
      rw [hcard_in, Finset.card_univ] at hcomp
      have hcast : ((Finset.univ.filter (fun y : Γ => x - y ∉ B)).card : ℝ) + (B.card : ℝ) =
          (Fintype.card Γ : ℝ) := by exact_mod_cast (by omega : _ + B.card = Fintype.card Γ)
      linarith
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrhs : ∑ x : Γ, ∑ y ∈ Finset.univ.filter (fun y : Γ => x - y ∉ B),
      (∑ S ∈ Finset.univ.filter (fun S : Finset Γ => x ∈ S ∧ y ∈ S), w S) =
      (n : ℝ) * ((n : ℝ) - 1) * (∑ S : Finset Γ, w S) := by
    have hswap :
        ∑ x : Γ, ∑ y ∈ Finset.univ.filter (fun y : Γ => x - y ∉ B),
          (∑ S ∈ Finset.univ.filter (fun S : Finset Γ => x ∈ S ∧ y ∈ S), w S) =
        ∑ S : Finset Γ, w S *
          ((∑ x ∈ S, (S.filter (fun y => x - y ∉ B)).card : ℕ) : ℝ) := by
      have hstep1 :
          ∑ x : Γ, ∑ y ∈ Finset.univ.filter (fun y : Γ => x - y ∉ B),
            (∑ S ∈ Finset.univ.filter (fun S : Finset Γ => x ∈ S ∧ y ∈ S), w S) =
          ∑ x : Γ, ∑ y : Γ, ∑ S : Finset Γ,
            if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : x - y ∉ B
        · simp [hxy, Finset.sum_filter]
        · simp [hxy]
      rw [hstep1]
      trans ∑ S : Finset Γ, ∑ x : Γ, ∑ y : Γ,
          if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S else 0
      · calc ∑ x : Γ, ∑ y : Γ, ∑ S : Finset Γ,
              (if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S else 0)
            = ∑ x : Γ, ∑ S : Finset Γ, ∑ y : Γ,
              (if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ S : Finset Γ, ∑ x : Γ, ∑ y : Γ,
              (if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S else 0) := Finset.sum_comm
      · refine Finset.sum_congr rfl fun S _ => ?_
        have hinnerS :
            ∑ x : Γ, ∑ y : Γ, (if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S else 0) =
            ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x - y ∉ B), w S := by
          trans ∑ x ∈ S, ∑ y : Γ, (if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S else 0)
          · symm
            apply Finset.sum_subset (Finset.subset_univ S)
            intro x _ hx
            exact Finset.sum_eq_zero fun y _ => by simp [hx]
          · refine Finset.sum_congr rfl fun x hx => ?_
            trans ∑ y ∈ S, (if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S else 0)
            · symm
              apply Finset.sum_subset (Finset.subset_univ S)
              intro y _ hy
              simp [hy]
            · rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun y hy => ?_
              by_cases hxy : x - y ∉ B <;> simp [hx, hxy, hy]
        rw [hinnerS]
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hw : w S = 0
    · simp [hw]
    · obtain ⟨hcard, hclique⟩ := hdecomp.supported S hw
      have hcount : ∀ x ∈ S, (S.filter (fun y => x - y ∉ B)).card = n - 1 := by
        intro x hx
        have heq : S.filter (fun y => x - y ∉ B) = S.erase x := by
          ext y
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hy, hxy⟩
            refine ⟨?_, hy⟩
            intro hyx
            subst hyx
            simp [h0B] at hxy
          · rintro ⟨hyx, hy⟩
            exact ⟨hy, hclique x hx y hy (Ne.symm hyx)⟩
        rw [heq, Finset.card_erase_of_mem hx, hcard]
      have hsum_nat : ∑ x ∈ S, (S.filter (fun y => x - y ∉ B)).card = n * (n - 1) := by
        rw [Finset.sum_congr rfl hcount, Finset.sum_const, hcard, smul_eq_mul]
      rw [hsum_nat]
      have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
        ring
      rw [hcast]
      ring
  linarith

/-- Proposition 1.1(a): Finite spectral upper bound on fractional `K_n`-decompositions of
    `Cay(Γ, Γ \ B)` for any finite abelian group `Γ`, forbidden set `B ∋ 0`,
    and nontrivial character `χ : Γ → ℂ` with positive real Fourier average `B_hat(χ)`. -/
theorem spectral_upper_bound_prop_1_1a {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {B : Finset Γ} {n : ℕ} {w : Finset Γ → ℝ}
    (h0B : (0 : Γ) ∈ B) (hB_lt : B.card < Fintype.card Γ) (hn : 2 ≤ n)
    (hdecomp : IsFracCliqueDecomp B n w)
    (χ : Γ → ℂ) (hχ_add : ∀ x y : Γ, χ (x + y) = χ x * χ y)
    (hχ_conj : ∀ x : Γ, star (χ x) = χ (-x))
    (hχ_nontriv : ∃ g : Γ, χ g ≠ 1)
    (hB_hat_pos : 0 < (1 / (B.card : ℝ)) * ∑ x ∈ B, (χ x).re) :
    let U : ℝ := (Fintype.card Γ : ℝ) / (B.card : ℝ)
    let B_hat : ℝ := (1 / (B.card : ℝ)) * ∑ x ∈ B, (χ x).re
    (n : ℝ) ≤ 1 + (U - 1) / B_hat := by
  intro U B_hat
  have hχ0 : χ 0 = 1 := by
    obtain ⟨g, _⟩ := hχ_nontriv
    have hmul : χ g = χ g * χ 0 := by simpa using hχ_add g 0
    have hnz : χ g ≠ 0 := by
      intro h0
      have hall : ∀ x : Γ, χ x = 0 := fun x => by
        have hx : χ (x + 0) = χ x * χ 0 := hχ_add x 0
        have h0' : χ 0 = 0 := by
          have : χ (g + (-g)) = χ g * χ (-g) := hχ_add g (-g)
          simp [h0] at this
          exact this
        simp [h0'] at hx
        exact hx
      have hsum0 : ∑ x ∈ B, (χ x).re = 0 := by simp [hall]
      rw [hsum0, mul_zero] at hB_hat_pos
      exact lt_irrefl 0 hB_hat_pos
    exact mul_left_cancel₀ hnz (by simpa using hmul.symm)
  have hχ_sum_zero : ∑ x : Γ, χ x = 0 := by
    obtain ⟨g, hg⟩ := hχ_nontriv
    have hshift : χ g * (∑ x : Γ, χ x) = ∑ x : Γ, χ x := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun x => ?_
      exact (hχ_add g x).symm
    have hsub : (χ g - 1) * (∑ x : Γ, χ x) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg)
  have hχ_sub : ∀ x y : Γ, χ x * star (χ y) = χ (x - y) := fun x y => by
    rw [hχ_conj, ← hχ_add, sub_eq_add_neg]
  have hnonneg : 0 ≤ ∑ S : Finset Γ, w S * Complex.normSq (∑ x ∈ S, χ x) :=
    Finset.sum_nonneg fun S _ => mul_nonneg (hdecomp.nonneg S) (Complex.normSq_nonneg _)
  have hexpand : ∀ S : Finset Γ,
      Complex.normSq (∑ x ∈ S, χ x) = ∑ x ∈ S, ∑ y ∈ S, (χ (x - y)).re := by
    intro S
    have hns : ((Complex.normSq (∑ x ∈ S, χ x) : ℝ) : ℂ) =
        (∑ x ∈ S, χ x) * star (∑ x ∈ S, χ x) := by
      exact (Complex.mul_conj (∑ x ∈ S, χ x)).symm
    have hprod : (∑ x ∈ S, χ x) * star (∑ x ∈ S, χ x) =
        ∑ x ∈ S, ∑ y ∈ S, χ (x - y) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => hχ_sub x y
    have hre := congrArg Complex.re (hns.trans hprod)
    simpa only [Complex.ofReal_re, Complex.re_sum] using hre
  have hclique_eval :
      ∑ S : Finset Γ, w S * Complex.normSq (∑ x ∈ S, χ x) =
        (n : ℝ) * (∑ S : Finset Γ, w S) -
          (Fintype.card Γ : ℝ) * (∑ z ∈ B, (χ z).re) := by
    have hstep1 :
        ∑ S : Finset Γ, w S * Complex.normSq (∑ x ∈ S, χ x) =
        ∑ S : Finset Γ, w S * (S.card : ℝ) +
          ∑ S : Finset Γ, w S * (∑ x ∈ S, ∑ y ∈ S.erase x, (χ (x - y)).re) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hexpand S, ← mul_add]
      congr 1
      have hinner : ∀ x ∈ S,
          ∑ y ∈ S, (χ (x - y)).re = 1 + ∑ y ∈ S.erase x, (χ (x - y)).re := by
        intro x hx
        rw [← Finset.add_sum_erase _ _ hx, sub_self, hχ0, Complex.one_re]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have hterm1 : ∑ S : Finset Γ, w S * (S.card : ℝ) = (n : ℝ) * (∑ S : Finset Γ, w S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hw : w S = 0
      · simp [hw]
      · rw [(hdecomp.supported S hw).1]; ring
    have hterm2 :
        ∑ S : Finset Γ, w S * (∑ x ∈ S, ∑ y ∈ S.erase x, (χ (x - y)).re) =
        -(Fintype.card Γ : ℝ) * (∑ z ∈ B, (χ z).re) := by
      have hA :
          ∑ S : Finset Γ, w S * (∑ x ∈ S, ∑ y ∈ S.erase x, (χ (x - y)).re) =
          ∑ S : Finset Γ, ∑ x : Γ, ∑ y : Γ,
            if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S * (χ (x - y)).re else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hw : w S = 0
        · simp [hw]
        · obtain ⟨_, hcl⟩ := hdecomp.supported S hw
          rw [Finset.mul_sum]
          have h1 : ∀ x ∈ S, w S * ∑ y ∈ S.erase x, (χ (x - y)).re =
              ∑ y : Γ, if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S * (χ (x - y)).re else 0 := by
            intro x hx
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun y _ => rfl
            ext y
            simp only [mem_erase, mem_filter, mem_univ, true_and, hx]
            constructor
            · rintro ⟨hyx, hy⟩
              exact ⟨hcl x hx y hy (Ne.symm hyx), hy⟩
            · rintro ⟨hxy, hy⟩
              refine ⟨?_, hy⟩
              intro hyx
              subst hyx
              simp [h0B] at hxy
          rw [Finset.sum_congr rfl h1]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro x _ hx
          exact Finset.sum_eq_zero fun y _ => by simp [hx]
      have hB :
          ∑ S : Finset Γ, ∑ x : Γ, ∑ y : Γ,
            (if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S * (χ (x - y)).re else 0) =
          ∑ x : Γ, ∑ y : Γ, if x - y ∉ B then (χ (x - y)).re else 0 := by
        trans ∑ x : Γ, ∑ y : Γ, ∑ S : Finset Γ,
            if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S * (χ (x - y)).re else 0
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x - y ∉ B
          · have hlhs_eq :
                (∑ S : Finset Γ, if x - y ∉ B ∧ x ∈ S ∧ y ∈ S then w S * (χ (x - y)).re else 0) =
                (∑ S ∈ Finset.univ.filter (fun S : Finset Γ => x ∈ S ∧ y ∈ S), w S) *
                  (χ (x - y)).re := by
              rw [Finset.sum_mul, Finset.sum_filter]
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hS : x ∈ S ∧ y ∈ S <;> simp [hxy, hS]
            rw [hlhs_eq, hdecomp.edge_cover x y hxy, one_mul, eq_comm, ite_eq_left_iff]
            intro hc
            exact absurd hxy hc
          · simp [hxy]
      have hC :
          ∑ x : Γ, ∑ y : Γ, (if x - y ∉ B then (χ (x - y)).re else 0) =
          -(Fintype.card Γ : ℝ) * (∑ z ∈ B, (χ z).re) := by
        have hre_zero : ∑ z : Γ, (χ z).re = 0 := by
          have := congrArg Complex.re hχ_sum_zero
          simpa only [Complex.re_sum, Complex.zero_re] using this
        have hinner : ∀ x : Γ,
            ∑ y : Γ, (if x - y ∉ B then (χ (x - y)).re else 0) = -∑ z ∈ B, (χ z).re := by
          intro x
          have hshift :
              ∑ y : Γ, (if x - y ∉ B then (χ (x - y)).re else 0) =
              ∑ z : Γ, (if z ∉ B then (χ z).re else 0) := by
            refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => rfl
          rw [hshift]
          have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Γ))
            (p := fun z => z ∈ B) (f := fun z => (χ z).re)
          have hB_filt : Finset.univ.filter (fun z : Γ => z ∈ B) = B := by ext z; simp
          rw [hB_filt, hre_zero] at hsplit
          rw [← Finset.sum_filter]
          linarith
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      rw [hA, hB, hC]
    linarith
  have htot := fracCliqueDecomp_total_weight h0B hn hdecomp
  have hB_pos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0B⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hW_eq : ∑ S : Finset Γ, w S =
      (Fintype.card Γ : ℝ) * ((Fintype.card Γ : ℝ) - (B.card : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [eq_div_iff (mul_pos hn_pos hn1_pos).ne']
    linarith
  rw [hclique_eval, hW_eq] at hnonneg
  have hsumB_eq : ∑ z ∈ B, (χ z).re = (B.card : ℝ) * B_hat := by
    dsimp only [B_hat]
    field_simp [ne_of_gt hB_pos]
  rw [hsumB_eq] at hnonneg
  have hG_pos : (0 : ℝ) < Fintype.card Γ := by
    exact_mod_cast (lt_trans (Finset.card_pos.mpr ⟨0, h0B⟩) hB_lt)
  have hU_sub : U - 1 = ((Fintype.card Γ : ℝ) - (B.card : ℝ)) / (B.card : ℝ) := by
    dsimp only [U]
    field_simp [ne_of_gt hB_pos]
  have hcancel :
      0 ≤ (Fintype.card Γ : ℝ) * (B.card : ℝ) / ((n : ℝ) - 1) *
        ((((Fintype.card Γ : ℝ) - (B.card : ℝ)) / (B.card : ℝ)) - ((n : ℝ) - 1) * B_hat) := by
    have heq :
        (n : ℝ) * ((Fintype.card Γ : ℝ) * ((Fintype.card Γ : ℝ) - (B.card : ℝ)) /
          ((n : ℝ) * ((n : ℝ) - 1))) - (Fintype.card Γ : ℝ) * ((B.card : ℝ) * B_hat) =
        (Fintype.card Γ : ℝ) * (B.card : ℝ) / ((n : ℝ) - 1) *
          ((((Fintype.card Γ : ℝ) - (B.card : ℝ)) / (B.card : ℝ)) - ((n : ℝ) - 1) * B_hat) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos, ne_of_gt hB_pos]
    linarith
  have hpref : 0 < (Fintype.card Γ : ℝ) * (B.card : ℝ) / ((n : ℝ) - 1) := by positivity
  have hinner := nonneg_of_mul_nonneg_right hcancel hpref
  have hdiv : (n : ℝ) - 1 ≤ (U - 1) / B_hat := by
    rw [le_div_iff₀ hB_hat_pos, hU_sub]
    linarith
  linarith

/-- Second clause of Proposition 1.1(a): if a nontrivial character `χ` is identically `1` on `B`
    (e.g., `B` is contained in a proper subgroup `H < Γ`, so `Cay(Γ, B \ {0})` is disconnected),
    then `B_hat(χ) = 1` and `n <= U`. -/
theorem disconnected_forbidden_spectral_le_U {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {B : Finset Γ} {n : ℕ} {w : Finset Γ → ℝ}
    (h0B : (0 : Γ) ∈ B) (hB_lt : B.card < Fintype.card Γ) (hn : 2 ≤ n)
    (hdecomp : IsFracCliqueDecomp B n w)
    (χ : Γ → ℂ) (hχ_add : ∀ x y : Γ, χ (x + y) = χ x * χ y)
    (hχ_conj : ∀ x : Γ, star (χ x) = χ (-x))
    (hχ_nontriv : ∃ g : Γ, χ g ≠ 1)
    (hχ_on_B : ∀ x ∈ B, χ x = 1) :
    (n : ℝ) ≤ (Fintype.card Γ : ℝ) / (B.card : ℝ) := by
  have hB_pos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0B⟩
  have hB_hat : (1 / (B.card : ℝ)) * ∑ x ∈ B, (χ x).re = 1 := by
    have hsum : ∑ x ∈ B, (χ x).re = (B.card : ℝ) := by
      have : ∀ x ∈ B, (χ x).re = 1 := fun x hx => by rw [hχ_on_B x hx, Complex.one_re]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    field_simp [ne_of_gt hB_pos]
  have hbound := spectral_upper_bound_prop_1_1a h0B hB_lt hn hdecomp χ hχ_add hχ_conj hχ_nontriv
    (by linarith)
  dsimp only at hbound
  rw [hB_hat, div_one] at hbound
  linarith

/-! ## 3. Section 10.1: `C_5` Blow-Up Obstruction -/

/-- The `C_5` blow-up forbidden set in `ZMod m × ZMod 5`:
    `{(0, 0)} ∪ {(i, 1) : i ∈ ZMod m} ∪ {(i, 4) : i ∈ ZMod m}`. -/
def c5Forbidden (m : ℕ) [NeZero m] : Finset (ZMod m × ZMod 5) :=
  Finset.univ.filter (fun p => p = (0, 0) ∨ p.2 = 1 ∨ p.2 = 4)

/-- Overlap count `|B ∩ (B + x)|` for the `C_5` blow-up forbidden set in `ZMod m × ZMod 5`. -/
def c5OverlapCount (m : ℕ) [NeZero m] (x : ZMod m × ZMod 5) : ℕ :=
  ((c5Forbidden m) ∩ (c5Forbidden m).image (· + x)).card

/-- Exhaustive case split on `ZMod 5` preserving literal numerals `0, 1, 2, 3, 4`. -/
private lemma zmod5_cases (b : ZMod 5) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by
  revert b; decide

/-- Exact size `D = |B| = 2m + 1` for the `C_5` blow-up forbidden set. -/
theorem c5Forbidden_card (m : ℕ) [NeZero m] :
    (c5Forbidden m).card = 2 * m + 1 := by
  unfold c5Forbidden
  have hdisj :
      Finset.univ.filter (fun p : ZMod m × ZMod 5 => p = (0, 0) ∨ p.2 = 1 ∨ p.2 = 4) =
      {(0, 0)} ∪ ((Finset.univ : Finset (ZMod m)) ×ˢ ({1, 4} : Finset (ZMod 5))) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_product,
      mem_insert, Prod.mk.injEq]
  rw [hdisj, Finset.card_union_of_disjoint]
  · rw [Finset.card_singleton, Finset.card_product, Finset.card_univ, ZMod.card]
    have h14 : ({1, 4} : Finset (ZMod 5)).card = 2 := by decide
    rw [h14]
    ring
  · rw [Finset.disjoint_singleton_left]
    simp only [mem_product, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    decide

/-- Symmetry `B = -B` and `0 ∈ B` for the `C_5` blow-up forbidden set. -/
theorem c5Forbidden_symm_and_zero (m : ℕ) [NeZero m] :
    (0, 0) ∈ c5Forbidden m ∧ ∀ x ∈ c5Forbidden m, -x ∈ c5Forbidden m := by
  constructor
  · simp [c5Forbidden]
  · intro ⟨a, b⟩ hx
    simp only [c5Forbidden, mem_filter, mem_univ, true_and, Prod.mk.injEq, Prod.snd_neg] at hx ⊢
    rcases hx with ⟨rfl, rfl⟩ | rfl | rfl
    · left; simp
    · right; right; exact (by decide : (-1 : ZMod 5) = 4)
    · right; left; exact (by decide : (-4 : ZMod 5) = 1)

/-- Exact overlap counts for all offsets in the `C_5` blow-up forbidden set:
    - `(0, 0)` has overlap `2m + 1`,
    - `(a, 0)` with `a ≠ 0` (exterior, same blow-up class) has overlap `2m`,
    - `(a, 1)` and `(a, 4)` (nonzero forbidden offsets) each have overlap `2`,
    - `(a, 2)` and `(a, 3)` (exterior, distinct classes) each have overlap `m`. -/
theorem c5OverlapCount_cases (m : ℕ) [NeZero m] (a : ZMod m) (b : ZMod 5) :
    c5OverlapCount m (a, b) =
      if b = 0 then (if a = 0 then 2 * m + 1 else 2 * m)
      else if b = 1 ∨ b = 4 then 2
      else m := by
  unfold c5OverlapCount
  have hset : (c5Forbidden m) ∩ (c5Forbidden m).image (· + (a, b)) =
      Finset.univ.filter (fun y : ZMod m × ZMod 5 =>
        y ∈ c5Forbidden m ∧ y - (a, b) ∈ c5Forbidden m) := by
    ext y
    simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      exact ⟨hy, by simpa using hz⟩
    · rintro ⟨hy, hyx⟩
      exact ⟨hy, y - (a, b), hyx, sub_add_cancel y (a, b)⟩
  rw [hset]
  rcases zmod5_cases b with rfl | rfl | rfl | rfl | rfl
  · -- b = 0
    simp only [↓reduceIte]
    by_cases ha : a = 0
    · subst ha
      have heq : Finset.univ.filter (fun y : ZMod m × ZMod 5 =>
          y ∈ c5Forbidden m ∧ y - ((0 : ZMod m), (0 : ZMod 5)) ∈ c5Forbidden m) = c5Forbidden m := by
        ext ⟨u, v⟩
        simp only [mem_filter, mem_univ, true_and, Prod.mk_sub_mk, sub_zero, and_self]
      rw [heq, c5Forbidden_card]
      simp
    · have heq : Finset.univ.filter (fun y : ZMod m × ZMod 5 =>
          y ∈ c5Forbidden m ∧ y - (a, (0 : ZMod 5)) ∈ c5Forbidden m) =
          (Finset.univ : Finset (ZMod m)) ×ˢ ({1, 4} : Finset (ZMod 5)) := by
        ext ⟨u, v⟩
        simp only [mem_filter, mem_univ, true_and, c5Forbidden, mem_product, mem_insert,
          mem_singleton, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
        constructor
        · rintro ⟨(⟨rfl, rfl⟩ | rfl | rfl), (⟨h1, _⟩ | h2 | h3)⟩
          · exact absurd (by simpa [sub_eq_zero] using h1.symm) ha
          · exact absurd h2 (by decide)
          · exact absurd h3 (by decide)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
      rw [heq, Finset.card_product, Finset.card_univ, ZMod.card]
      have h14 : ({1, 4} : Finset (ZMod 5)).card = 2 := by decide
      rw [h14]
      simp [ha, mul_comm]
  · -- b = 1
    have heq : Finset.univ.filter (fun y : ZMod m × ZMod 5 =>
        y ∈ c5Forbidden m ∧ y - (a, (1 : ZMod 5)) ∈ c5Forbidden m) = {(0, 0), (a, 1)} := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, c5Forbidden, mem_insert, mem_singleton,
        Prod.mk_sub_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | rfl | rfl), (⟨h1, h2⟩ | h3 | h4)⟩
        · left; exact ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨sub_eq_zero.mp h1, rfl⟩
        · exact absurd h3 (by decide)
        · exact absurd h4 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h4 (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (by decide))⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inl ⟨sub_self _, sub_self _⟩⟩
    rw [heq, Finset.card_pair]
    · have h10 : (1 : ZMod 5) ≠ 0 := by decide
      simp [h10]
    · intro h; injection h with _ h2; exact absurd h2 (by decide)
  · -- b = 2
    have heq : Finset.univ.filter (fun y : ZMod m × ZMod 5 =>
        y ∈ c5Forbidden m ∧ y - (a, (2 : ZMod 5)) ∈ c5Forbidden m) =
        (Finset.univ : Finset (ZMod m)) ×ˢ ({1} : Finset (ZMod 5)) := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, c5Forbidden, mem_product, mem_singleton,
        Prod.mk_sub_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | rfl | rfl), (⟨_, h2⟩ | h3 | h4)⟩
        · exact absurd h2 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h4 (by decide)
        · rfl
        · rfl
        · rfl
        · exact absurd h2 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h4 (by decide)
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (by decide))⟩
    rw [heq, Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_singleton, mul_one]
    have h20 : (2 : ZMod 5) ≠ 0 := by decide
    have h21 : ¬ ((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 4) := by decide
    simp [h20, h21]
  · -- b = 3
    have heq : Finset.univ.filter (fun y : ZMod m × ZMod 5 =>
        y ∈ c5Forbidden m ∧ y - (a, (3 : ZMod 5)) ∈ c5Forbidden m) =
        (Finset.univ : Finset (ZMod m)) ×ˢ ({4} : Finset (ZMod 5)) := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, c5Forbidden, mem_product, mem_singleton,
        Prod.mk_sub_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | rfl | rfl), (⟨_, h2⟩ | h3 | h4)⟩
        · exact absurd h2 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h4 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h4 (by decide)
        · rfl
        · rfl
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl (by decide))⟩
    rw [heq, Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_singleton, mul_one]
    have h30 : (3 : ZMod 5) ≠ 0 := by decide
    have h31 : ¬ ((3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = 4) := by decide
    simp [h30, h31]
  · -- b = 4
    have heq : Finset.univ.filter (fun y : ZMod m × ZMod 5 =>
        y ∈ c5Forbidden m ∧ y - (a, (4 : ZMod 5)) ∈ c5Forbidden m) = {(0, 0), (a, 4)} := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, c5Forbidden, mem_insert, mem_singleton,
        Prod.mk_sub_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | rfl | rfl), (⟨h1, h2⟩ | h3 | h4)⟩
        · left; exact ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
        · exact absurd h2 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h4 (by decide)
        · right; exact ⟨sub_eq_zero.mp h1, rfl⟩
        · exact absurd h3 (by decide)
        · exact absurd h4 (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inl ⟨sub_self _, sub_self _⟩⟩
    rw [heq, Finset.card_pair]
    · have h40 : (4 : ZMod 5) ≠ 0 := by decide
      simp [h40]
    · intro h; injection h with _ h2; exact absurd h2 (by decide)

/-- Exact core overlap parameter for the `C_5` blow-up: `eta_core = (6m + 1) / (2m + 1)^2`. -/
theorem c5_eta_core_exact (m : ℕ) [NeZero m] :
    (1 / ((c5Forbidden m).card : ℝ)) *
        ∑ x ∈ c5Forbidden m, ((c5OverlapCount m x : ℝ) / ((c5Forbidden m).card : ℝ)) =
      (6 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 := by
  have hsum_nat : ∑ x ∈ c5Forbidden m, c5OverlapCount m x = 6 * m + 1 := by
    have hdisj :
        c5Forbidden m =
        {(0, 0)} ∪ ((Finset.univ : Finset (ZMod m)) ×ˢ ({1, 4} : Finset (ZMod 5))) := by
      ext ⟨a, b⟩
      simp only [c5Forbidden, mem_filter, mem_univ, true_and, mem_union, mem_singleton,
        mem_product, mem_insert, Prod.mk.injEq]
    rw [hdisj, Finset.sum_union]
    · rw [Finset.sum_singleton, c5OverlapCount_cases]
      simp only [↓reduceIte]
      have hprod : ∑ x ∈ (Finset.univ : Finset (ZMod m)) ×ˢ ({1, 4} : Finset (ZMod 5)),
          c5OverlapCount m x = 4 * m := by
        have hconst : ∀ x ∈ (Finset.univ : Finset (ZMod m)) ×ˢ ({1, 4} : Finset (ZMod 5)),
            c5OverlapCount m x = 2 := by
          rintro ⟨a, b⟩ hx
          simp only [mem_product, mem_univ, true_and, mem_insert, mem_singleton] at hx
          rw [c5OverlapCount_cases]
          rcases hx with rfl | rfl
          · have h10 : (1 : ZMod 5) ≠ 0 := by decide
            simp [h10]
          · have h40 : (4 : ZMod 5) ≠ 0 := by decide
            simp [h40]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product,
          Finset.card_univ, ZMod.card]
        have h14 : ({1, 4} : Finset (ZMod 5)).card = 2 := by decide
        rw [h14, smul_eq_mul]
        ring
      rw [hprod]
      ring
    · rw [Finset.disjoint_singleton_left]
      simp only [mem_product, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      decide
  rw [← Finset.sum_div, c5Forbidden_card]
  have hcast : (∑ x ∈ c5Forbidden m, (c5OverlapCount m x : ℝ)) = (6 * (m : ℝ) + 1) := by
    exact_mod_cast hsum_nat
  rw [hcast]
  have hD_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hD_ne]

/-- Exact exterior overlap parameter for the `C_5` blow-up (`m >= 2`):
    every `x ∉ B` has `I(x) <= 2m / (2m + 1)`, with equality attained at `(1, 0) ∉ B`. -/
theorem c5_eta_ext_exact (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    (∀ x ∉ c5Forbidden m,
      (c5OverlapCount m x : ℝ) / ((c5Forbidden m).card : ℝ) ≤
        (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) ∧
    (((1 : ZMod m), (0 : ZMod 5)) ∉ c5Forbidden m ∧
      (c5OverlapCount m ((1 : ZMod m), (0 : ZMod 5)) : ℝ) / ((c5Forbidden m).card : ℝ) =
        (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) := by
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    have : Fact (1 < m) := ⟨by omega⟩
    exact one_ne_zero
  constructor
  · rintro ⟨a, b⟩ hx
    rw [c5Forbidden_card, c5OverlapCount_cases]
    have hden_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    push_cast
    apply div_le_div_of_nonneg_right _ hden_pos.le
    rcases zmod5_cases b with rfl | rfl | rfl | rfl | rfl
    · have ha : a ≠ 0 := by
        intro h0; subst h0; exact hx (by simp [c5Forbidden])
      simp [ha]
    · exact absurd (by simp [c5Forbidden]) hx
    · have h20 : (2 : ZMod 5) ≠ 0 := by decide
      have h21 : ¬ ((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 4) := by decide
      simp [h20, h21]
      linarith
    · have h30 : (3 : ZMod 5) ≠ 0 := by decide
      have h31 : ¬ ((3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = 4) := by decide
      simp [h30, h31]
      linarith
    · exact absurd (by simp [c5Forbidden]) hx
  · refine ⟨?_, ?_⟩
    · simp only [c5Forbidden, mem_filter, mem_univ, true_and, Prod.mk.injEq, not_or]
      exact ⟨fun h => h1ne0 h.1, by decide, by decide⟩
    · rw [c5Forbidden_card, c5OverlapCount_cases]
      simp [h1ne0]

/-- Nonnegativity of `(Z - 2)(Z - 3)` for every integer `Z`, underlying Section 10.1. -/
theorem int_quad_two_three_nonneg (Z : ℤ) : (0 : ℝ) ≤ ((Z : ℝ) - 2) * ((Z : ℝ) - 3) := by
  have h : (0 : ℤ) ≤ (Z - 2) * (Z - 3) := by
    by_cases h2 : Z ≤ 2
    · have h3 : Z - 3 ≤ 0 := by omega
      have h2' : Z - 2 ≤ 0 := by omega
      nlinarith
    · have h3 : 0 ≤ Z - 3 := by omega
      have h2' : 0 ≤ Z - 2 := by omega
      nlinarith
  exact_mod_cast h

/-- Expectation form of the Section 10.1 integer obstruction: for any probability law `p` on
    a finite index set and integer occupancy `Z`, `E[Z(Z - 1)] - 4 * E[Z] + 6 >= 0`. -/
theorem c5_expectation_obstruction {ι : Type*} [Fintype ι] (p : ι → ℝ) (Z : ι → ℤ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    0 ≤ (∑ i, p i * ((Z i : ℝ) * ((Z i : ℝ) - 1))) -
      4 * (∑ i, p i * (Z i : ℝ)) + 6 := by
  have hnonneg : 0 ≤ ∑ i, p i * (((Z i : ℝ) - 2) * ((Z i : ℝ) - 3)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) (int_quad_two_three_nonneg (Z i))
  have hexp :
      ∑ i, p i * (((Z i : ℝ) - 2) * ((Z i : ℝ) - 3)) =
      (∑ i, p i * ((Z i : ℝ) * ((Z i : ℝ) - 1))) - 4 * (∑ i, p i * (Z i : ℝ)) + 6 := by
    have hpt : ∀ i, p i * (((Z i : ℝ) - 2) * ((Z i : ℝ) - 3)) =
        p i * ((Z i : ℝ) * ((Z i : ℝ) - 1)) - 4 * (p i * (Z i : ℝ)) + 6 * p i := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
    ring
  linarith

/-- Exact `C_5` limiting obstruction value `-1/4` at `c = 1` (Section 10.1). -/
theorem c5_obstruction_at_one : (15 : ℝ) / 4 * 1 ^ 2 - 10 * 1 + 6 = -1 / 4 := by
  norm_num

/-- Exact `C_5` limiting obstruction interval: `(15/4) * c^2 - 10 * c + 6 < 0` for all
    `(20 - 2 * sqrt 10) / 15 < c <= 1`. -/
theorem c5_obstruction_interval {c : ℝ}
    (hc_lo : (20 - 2 * Real.sqrt 10) / 15 < c) (hc_hi : c ≤ 1) :
    (15 : ℝ) / 4 * c ^ 2 - 10 * c + 6 < 0 := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs10 : (3 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hfac : (15 : ℝ) / 4 * c ^ 2 - 10 * c + 6 =
      (15 / 4 : ℝ) * (c - (20 - 2 * Real.sqrt 10) / 15) * (c - (20 + 2 * Real.sqrt 10) / 15) := by
    linear_combination (1 / 15 : ℝ) * h10
  rw [hfac]
  have hpos : 0 < c - (20 - 2 * Real.sqrt 10) / 15 := sub_pos.mpr hc_lo
  have hneg : c - (20 + 2 * Real.sqrt 10) / 15 < 0 := by linarith
  nlinarith

end PhysicsRealizability.HammingAndCayley
