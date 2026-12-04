module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriRankLocal

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pointwise Exclusion of Second Fundamental Form Rank Two and Nondegenerate Rank One

Minimal higher-order jet degrees, Euler's binary homogeneous identity, and pointwise exclusion of
second fundamental form rank $2$ and nondegenerate rank $1$ on smooth nondegenerate $2$-secant
defective surfaces in $\mathbb{P}^5_K$.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.coord_inr_notMem_affIdeal`,
  `exists_minDeg_jetW_of_quadJetW_eq_zero`, `euler_homogeneous_two`: normal-coordinate
  non-membership in $I(X_{\mathrm{aff}})$, minimal jet degree extraction when $q_c = 0$, and
  Euler's homogeneous polynomial identity.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.not_sffQuadRank_eq_two`: no normalized Severi point
  has second fundamental form rank $2$.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.hessDet2_eq_zero_of_sffQuadRank_eq_one`: over an
  algebraically closed field of characteristic zero, any normalized Severi point of rank $1$ has
  vanishing Hessian determinant on its quadratic jet components.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

section PointwiseExclusions

private lemma notMem_affIdeal_of_totalDegree_le_one {K : Type*} [Field K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {G : MvPolynomial (Fin 2 ⊕ Fin 3) K} (hdeg : G.totalDegree ≤ 1)
    {uw₀ : Fin 2 ⊕ Fin 3 → K} (hne : eval uw₀ G ≠ 0) :
    G ∉ affIdeal K X := by
  classical
  intro hm
  let H := homogPoly 1 G
  have hH_hom : H.IsHomogeneous 1 := isHomogeneous_homogPoly hdeg
  have hmemI : H ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) :=
    (dehomAlgHom_mem_affIdeal_iff hX hH_hom).mp (by simpa [H] using hm)
  have hlin_eval : ∀ v : Fin 6 → K,
      eval v H = ∑ i : Fin 6, H.coeff (Finsupp.single i 1) * v i := fun v ↦ by
    conv_lhs => rw [H.as_sum, map_sum]
    have hsupp : ∀ m ∈ H.support, ∃ i : Fin 6, m = Finsupp.single i 1 := fun m hm_s ↦ by
      have hd := hH_hom (mem_support_iff.mp hm_s)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hd
      have hsum1 : ∑ i : Fin 6, m i = 1 := by simpa using hd
      obtain ⟨i, -, hi_ne⟩ : ∃ i ∈ Finset.univ, m i ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by omega)
      have hrest : ∀ j : Fin 6, j ≠ i → m j = 0 := fun j hji ↦ by
        have hs := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
        have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr hi_ne
        have hsum0 : ∑ x ∈ Finset.univ.erase i, m x = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have hmi1 : m i = 1 := by
        have hs := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
        rw [Finset.sum_eq_zero fun j hj ↦ hrest j (Finset.mem_erase.mp hj).1, add_zero] at hs
        exact hs.trans hsum1
      exact ⟨i, Finsupp.ext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [hmi1]
        · simp [hji, hrest j hji]⟩
    let injS : Fin 6 ↪ (Fin 6 →₀ ℕ) :=
      ⟨fun i ↦ Finsupp.single i 1, fun i j hij ↦ by
        by_contra hne_ij
        have := Finsupp.ext_iff.mp hij i
        simp [hne_ij] at this⟩
    have hsub : H.support ⊆ Finset.univ.map injS := fun m hm_s ↦ by
      obtain ⟨i, rfl⟩ := hsupp m hm_s
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [Finset.sum_subset hsub (fun m _ hm_n ↦ by
      rw [notMem_support_iff.mp hm_n, monomial_zero, map_zero]), Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_monomial]
    change H.coeff (Finsupp.single i 1) * ((Finsupp.single i 1).prod fun n e ↦ v n ^ e) = _
    rw [Finsupp.prod_single_index (by simp), pow_one]
  let ℓ : (Fin 6 → K) →ₗ[K] K :=
    { toFun := fun v ↦ ∑ i : Fin 6, H.coeff (Finsupp.single i 1) * v i
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hle : Submodule.span K (Projectivization.affineCone X) ≤ LinearMap.ker ℓ :=
    Submodule.span_le.mpr fun v hv ↦ LinearMap.mem_ker.mpr <| by
      change ∑ i : Fin 6, H.coeff (Finsupp.single i 1) * v i = 0
      rw [← hlin_eval v]
      simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hmemI v hv
  rw [span_affineCone_eq_top_of_isNondegenerate hX.1.2.2.2.1] at hle
  have h0 : eval (affLift uw₀) H = 0 := (hlin_eval (affLift uw₀)).trans (hle Submodule.mem_top)
  rw [← eval_dehomAlgHom, show dehomAlgHom K H = G by simp [H]] at h0
  exact hne h0

/-- Nondegeneracy excludes every normal coordinate $w_c$ from $I(X_{\mathrm{aff}})$. -/
theorem coord_inr_notMem_affIdeal {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    (hX : IsNormalizedSeveriAtOrigin K X) (c : Fin 3) :
    (MvPolynomial.X (Sum.inr c) : MvPolynomial (Fin 2 ⊕ Fin 3) K) ∉ affIdeal K X :=
  notMem_affIdeal_of_totalDegree_le_one hX (by simp [MvPolynomial.totalDegree_X])
    (uw₀ := Pi.single (Sum.inr c) 1) (by simp)

private lemma isHomogeneous_hasMinDeg {K : Type*} [CommSemiring K] {d : ℕ}
    {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous d) : HasMinDeg d P := by
  rw [hasMinDeg_iff_homogeneousComponent]
  intro k hk; ext s
  have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
  rw [MvPolynomial.coeff_homogeneousComponent, hz0]
  split_ifs with hs
  · by_contra hc0
    have hd_s := hP hc0
    change (s.sum fun _ e ↦ e) = k at hs
    rw [Finsupp.weight_apply,
      show (s.sum fun i e ↦ e • (1 : Fin 2 → ℕ) i) = s.sum fun _ e ↦ e by simp] at hd_s
    omega
  · rfl

private lemma exists_minDeg_of_seq {K : Type*} [Field K]
    (u : ℕ → MvPolynomial (Fin 2) K)
    (hu_two : ∀ k : ℕ, HasMinDeg 2 (u k))
    (hu_hom2 : ∀ k : ℕ, 1 ≤ k → MvPolynomial.homogeneousComponent 2 (u k) = 0)
    (hu_step : ∀ k : ℕ, HasMinDeg (k + 2) (u (k + 1) - u k))
    (hnot_all : ∃ N₀ : ℕ, ¬ HasMinDeg (N₀ + 2) (u N₀)) :
    ∃ (m : ℕ) (h : MvPolynomial (Fin 2) K),
      3 ≤ m ∧ h ≠ 0 ∧ h.IsHomogeneous m ∧
      ∀ N : ℕ, m ≤ N → HasMinDeg (m + 1) (u N - h) := by
  classical
  obtain ⟨N₀, hnot_min⟩ := hnot_all
  let N₁ := N₀ + 3
  have hnot_N₁ : ¬ HasMinDeg (N₀ + 2) (u N₁) := fun hmin ↦ hnot_min <| by
    have h1 := hu_step N₀
    have h2 := hasMinDeg_mono (by omega : N₀ + 2 ≤ N₀ + 3) (hu_step (N₀ + 1))
    have h3 := hasMinDeg_mono (by omega : N₀ + 2 ≤ N₀ + 4) (hu_step (N₀ + 2))
    have hdiff : HasMinDeg (N₀ + 2) (u N₁ - u N₀) := by
      have heq : u N₁ - u N₀ =
          (u (N₀ + 3) - u (N₀ + 2)) + (u (N₀ + 2) - u (N₀ + 1)) +
          (u (N₀ + 1) - u N₀) := by dsimp only [N₁]; abel
      rw [heq]; exact hasMinDeg_add (hasMinDeg_add h3 h2) h1
    rw [show u N₀ = u N₁ - (u N₁ - u N₀) by abel]
    exact hasMinDeg_sub hmin hdiff
  rw [hasMinDeg_iff_homogeneousComponent] at hnot_N₁; push Not at hnot_N₁
  obtain ⟨d₀, hd₀_lt, hd₀_ne⟩ := hnot_N₁
  have hex : ∃ d : ℕ, MvPolynomial.homogeneousComponent d (u N₁) ≠ 0 := ⟨d₀, hd₀_ne⟩
  let m := Nat.find hex
  have hm_le_d₀ : m ≤ d₀ := Nat.find_min' hex hd₀_ne
  have hm_ne : MvPolynomial.homogeneousComponent m (u N₁) ≠ 0 := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt2
    exact hm_ne ((hasMinDeg_iff_homogeneousComponent 2 _).mp (hu_two N₁) m (by omega))
  have hm_ne2 : m ≠ 2 := fun hm2 ↦ hm_ne (by rw [hm2]; exact hu_hom2 N₁ (by dsimp only [N₁]; omega))
  have hm_ge3 : 3 ≤ m := by omega
  let h := MvPolynomial.homogeneousComponent m (u N₁)
  have hh_hom : h.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m _
  have hjet_N₁ : HasMinDeg (m + 1) (u N₁ - h) := by
    rw [hasMinDeg_iff_homogeneousComponent]
    intro d hd; rw [map_sub]
    by_cases hdm : d = m
    · subst hdm; rw [MvPolynomial.homogeneousComponent_of_mem hh_hom, ite_eq_left rfl, sub_self]
    · have hd_lt : d < m := by omega
      have h1 : MvPolynomial.homogeneousComponent d (u N₁) = 0 := by
        by_contra hne; exact (Nat.find_min hex hd_lt) hne
      have h2 :=
        (hasMinDeg_iff_homogeneousComponent m h).mp (isHomogeneous_hasMinDeg hh_hom) d hd_lt
      rw [h1, h2, sub_self]
  refine ⟨m, h, hm_ge3, hm_ne, hh_hom, fun N hN ↦ ?_⟩
  let M := max N N₁
  have hstep_ge : ∀ (a k : ℕ), m + 1 ≤ a + 2 → HasMinDeg (m + 1) (u (a + k) - u a) := by
    intro a k hma
    induction k with
    | zero => simpa using hasMinDeg_zero_right (m + 1)
    | succ k ih =>
      rw [← Nat.add_assoc,
        show u (a + k + 1) - u a = (u (a + k + 1) - u (a + k)) + (u (a + k) - u a) by abel]
      exact hasMinDeg_add (hasMinDeg_mono (by omega) (hu_step (a + k))) ih
  have hM_N₁ : HasMinDeg (m + 1) (u M - u N₁) := by
    have hk : M = N₁ + (M - N₁) := (Nat.add_sub_cancel' (le_max_right N N₁)).symm
    rw [hk]; exact hstep_ge N₁ (M - N₁) (by dsimp only [N₁]; omega)
  have hM_N : HasMinDeg (m + 1) (u M - u N) := by
    have hk : M = N + (M - N) := (Nat.add_sub_cancel' (le_max_left N N₁)).symm
    rw [hk]; exact hstep_ge N (M - N) (by omega)
  rw [show u N - h = (u N₁ - h) + (u M - u N₁) - (u M - u N) by abel]
  exact hasMinDeg_sub (hasMinDeg_add hjet_N₁ hM_N₁) hM_N

/-- Extraction of minimal jet degree $m \ge 3$ and nonzero leading homogeneous form $h$ when
`quadJetW f c = 0`. -/
theorem exists_minDeg_jetW_of_quadJetW_eq_zero {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    {c : Fin 3} (hq0 : quadJetW f c = 0) :
    ∃ (m : ℕ) (h : MvPolynomial (Fin 2) K),
      3 ≤ m ∧ h ≠ 0 ∧ h.IsHomogeneous m ∧
      ∀ N : ℕ, m ≤ N → HasMinDeg (m + 1) (jetW f N c - h) := by
  have hnot_aff := coord_inr_notMem_affIdeal hX c
  rw [mem_affIdeal_iff_forall_jetW hX hf] at hnot_aff
  push Not at hnot_aff
  simp only [aeval_X, Sum.elim_inr] at hnot_aff
  exact exists_minDeg_of_seq (fun k ↦ jetW f k c) (fun k ↦ hasMinDeg_jetW_two hf k c)
    (fun k hk ↦ (homogeneousComponent_two_jetW hf hk c).trans hq0)
    (fun k ↦ hasMinDeg_jetW_sub hf k c) hnot_aff

/-- Euler's homogeneous polynomial identity $u_0 \partial_0 P + u_1 \partial_1 P = d \cdot P$ on
$K[u_0, u_1]$. -/
theorem euler_homogeneous_two {K : Type*} [CommRing K] {d : ℕ}
    {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous d) :
    MvPolynomial.X 0 * pderiv 0 P + MvPolynomial.X 1 * pderiv 1 P = C (d : K) * P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hds : s 0 + s 1 = d := by
    have hd := hP (mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simpa using hd
  have hm_eq : monomial s (P.coeff s) =
      C (P.coeff s) * MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  rw [hm_eq]
  have hpX : ∀ (i j : Fin 2) (n : ℕ),
      MvPolynomial.X i * pderiv i (MvPolynomial.X j ^ n : MvPolynomial (Fin 2) K) =
        if j = i then C (n : K) * MvPolynomial.X j ^ n else 0 := fun i j n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pderiv_mul, mul_add, ← mul_assoc, ih, pderiv_X, Pi.single_apply]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, mul_one, Nat.cast_add, Nat.cast_one, map_add, map_one]
        ring
      · simp [hji]
  have hp0 : MvPolynomial.X (0 : Fin 2) * pderiv (0 : Fin 2)
      (C (P.coeff s) * MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) =
      C (s 0 : K) * (C (P.coeff s) * MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) := by
    rw [pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add, mul_add,
      show MvPolynomial.X (0 : Fin 2) * (C (P.coeff s) * pderiv 0 (MvPolynomial.X 0 ^ s 0) *
          MvPolynomial.X 1 ^ s 1) =
        C (P.coeff s) * (MvPolynomial.X (0 : Fin 2) * pderiv 0 (MvPolynomial.X 0 ^ s 0)) *
          MvPolynomial.X 1 ^ s 1 by ring,
      show MvPolynomial.X (0 : Fin 2) * (C (P.coeff s) * MvPolynomial.X 0 ^ s 0 *
          pderiv 0 (MvPolynomial.X 1 ^ s 1)) =
        C (P.coeff s) * MvPolynomial.X 0 ^ s 0 *
          (MvPolynomial.X (0 : Fin 2) * pderiv 0 (MvPolynomial.X 1 ^ s 1)) by ring,
      hpX 0 0 (s 0), hpX 0 1 (s 1), ite_eq_left rfl, ite_eq_right one_ne_zero]
    ring
  have hp1 : MvPolynomial.X (1 : Fin 2) * pderiv (1 : Fin 2)
      (C (P.coeff s) * MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) =
      C (s 1 : K) * (C (P.coeff s) * MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) := by
    rw [pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add, mul_add,
      show MvPolynomial.X (1 : Fin 2) * (C (P.coeff s) * pderiv 1 (MvPolynomial.X 0 ^ s 0) *
          MvPolynomial.X 1 ^ s 1) =
        C (P.coeff s) * (MvPolynomial.X (1 : Fin 2) * pderiv 1 (MvPolynomial.X 0 ^ s 0)) *
          MvPolynomial.X 1 ^ s 1 by ring,
      show MvPolynomial.X (1 : Fin 2) * (C (P.coeff s) * MvPolynomial.X 0 ^ s 0 *
          pderiv 1 (MvPolynomial.X 1 ^ s 1)) =
        C (P.coeff s) * MvPolynomial.X 0 ^ s 0 *
          (MvPolynomial.X (1 : Fin 2) * pderiv 1 (MvPolynomial.X 1 ^ s 1)) by ring,
      hpX 1 0 (s 0), hpX 1 1 (s 1), ite_eq_right zero_ne_one, ite_eq_left rfl]
    ring
  rw [hp0, hp1, ← hds, Nat.cast_add, map_add, add_mul]

private lemma hasMinDeg_mul3_sub {σ K : Type*} [CommRing K] {M : ℕ}
    {x₁ x₂ x₃ y₁ y₂ y₃ : MvPolynomial σ K} {a₁ a₂ a₃ e₁ e₂ e₃ : ℕ}
    (hx₂ : HasMinDeg a₂ x₂) (hx₃ : HasMinDeg a₃ x₃)
    (hy₁ : HasMinDeg a₁ y₁) (hy₂ : HasMinDeg a₂ y₂)
    (hd₁ : HasMinDeg e₁ (x₁ - y₁)) (hd₂ : HasMinDeg e₂ (x₂ - y₂))
    (hd₃ : HasMinDeg e₃ (x₃ - y₃))
    (h1 : M ≤ e₁ + a₂ + a₃) (h2 : M ≤ a₁ + e₂ + a₃) (h3 : M ≤ a₁ + a₂ + e₃) :
    HasMinDeg M (x₁ * x₂ * x₃ - y₁ * y₂ * y₃) := by
  have heq : x₁ * x₂ * x₃ - y₁ * y₂ * y₃ =
      (x₁ - y₁) * x₂ * x₃ + y₁ * (x₂ - y₂) * x₃ + y₁ * y₂ * (x₃ - y₃) := by ring
  rw [heq]
  exact hasMinDeg_add (hasMinDeg_add
    (hasMinDeg_mono h1 (hasMinDeg_mul (hasMinDeg_mul hd₁ hx₂) hx₃))
    (hasMinDeg_mono h2 (hasMinDeg_mul (hasMinDeg_mul hy₁ hd₂) hx₃)))
    (hasMinDeg_mono h3 (hasMinDeg_mul (hasMinDeg_mul hy₁ hy₂) hd₃))

private lemma isHomogeneous_pderiv_of_pos {K : Type*} [CommRing K] {d : ℕ} (_hd : 1 ≤ d)
    (i : Fin 2) {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous d) :
    (pderiv i P).IsHomogeneous (d - 1) := by
  intro s hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hs' : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have hdeg := hP hs'
  rw [Finsupp.weight_apply] at hdeg ⊢
  have h1 : ((s + Finsupp.single i 1).sum fun j e ↦ e • (1 : Fin 2 → ℕ) j) =
      (s + Finsupp.single i 1).sum fun _ e ↦ e := by simp
  have h2 : (s.sum fun j e ↦ e • (1 : Fin 2 → ℕ) j) = s.sum fun _ e ↦ e := by simp
  rw [h1, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hdeg
  rw [h2]; omega

/-- **Exclusion of Second Fundamental Form Rank $2$**: no normalized Severi surface has
`sffQuadRank K f = 2`. -/
theorem not_sffQuadRank_eq_two {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f) :
    sffQuadRank K f ≠ 2 := by
  intro hrk2
  obtain ⟨X', f', hX', hf', hli01, hq2_0⟩ := exists_tangNormal_quadJetW_rank_two hX hf hrk2
  clear hX hf hrk2 X f
  obtain ⟨m, hm_poly, hm_ge3, hhm_ne, hhm_hom, hjet2⟩ :=
    exists_minDeg_jetW_of_quadJetW_eq_zero hX' hf' hq2_0
  let M_orig : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2 ⊕ Fin 3) K) :=
    Matrix.of fun b col ↦
      ![MvPolynomial.X (Sum.inr b), cramerVec f' 0 (Sum.inr b), cramerVec f' 1 (Sum.inr b)] col
  have hdet_mem : M_orig.det ∈ affIdeal K X' := by
    have hdet_not : (jacW f').det ∉ affIdeal K X' := fun hm ↦ by
      have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX')
      rw [aeval_eq_eval, eval_zero_jacW_det hf'] at h0; exact one_ne_zero h0
    have hprod : (jacW f').det * M_orig.det ∈ affIdeal K X' :=
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
        rw [aeval_eq_eval, eval_mul]
        by_cases hδ : eval uw (jacW f').det = 0
        · simp [hδ]
        · have he0 : (Pi.single 0 (1 : K) : Fin 6 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 0
          have hlift0 : affLift uw ≠ 0 := affLift_ne_zero uw
          let p₀ := Projectivization.mk K (Pi.single 0 1) he0
          let pu := Projectivization.mk K (affLift uw) hlift0
          have hp₀X : p₀ ∈ X' := (Projectivization.mem_affineCone_iff_mk_mem he0).mp hX'.2.1
          have hpuX : pu ∈ X' := (Projectivization.mem_affineCone_iff_mk_mem hlift0).mp huw
          have hinf_pos := one_le_finrank_inf_affineTangentSpace hX'.1 hp₀X hpuX
          have hinf_ne_bot : (Projectivization.affineTangentSpace X' p₀ ⊓
              Projectivization.affineTangentSpace X' pu) ≠ ⊥ := fun hbot ↦ by
            rw [hbot, finrank_bot] at hinf_pos; omega
          obtain ⟨z, hz_mem, hz_ne0⟩ : ∃ z ∈ Projectivization.affineTangentSpace X' p₀ ⊓
              Projectivization.affineTangentSpace X' pu, z ≠ 0 := by
            by_contra hall0; push Not at hall0
            exact hinf_ne_bot (eq_bot_iff.mpr fun x hx ↦ hall0 x hx)
          have hz_p₀ : z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := by
            have h1 : z ∈ (Projectivization.affineTangentSpace X' p₀ : Set (Fin 6 → K)) := hz_mem.1
            rwa [hX'.2.2 he0] at h1
          have hz_pu := hz_mem.2
          rw [affineTangentSpace_affLift_eq hX' hf' huw hδ hlift0] at hz_pu
          let vtan : Fin 2 → Fin 6 → K := fun i ↦
            ![0, if 0 = i then 1 else 0, if 1 = i then 1 else 0,
              (eval uw (jacW f').det)⁻¹ * eval uw (cramerVec f' i (Sum.inr 0)),
              (eval uw (jacW f').det)⁻¹ * eval uw (cramerVec f' i (Sum.inr 1)),
              (eval uw (jacW f').det)⁻¹ * eval uw (cramerVec f' i (Sum.inr 2))]
          have hsub_span : Submodule.span K {affLift uw, vtan 0, vtan 1} ≤
              Submodule.span K (Set.range ![affLift uw, vtan 0, vtan 1]) :=
            Submodule.span_mono fun x hx ↦ by
              rcases hx with rfl | rfl | rfl
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
          have hm_lin := hsub_span hz_pu
          rw [← Fintype.range_linearCombination] at hm_lin
          obtain ⟨α, hα⟩ := hm_lin
          rw [Fintype.linearCombination_apply, Fin.sum_univ_three] at hα
          let β : Fin 3 → K := ![eval uw (jacW f').det * α 0, α 1, α 2]
          have hβ_ne0 : β ≠ 0 := fun hβ0 ↦ hz_ne0 <| by
            have hα0 : α 0 = 0 := (mul_eq_zero.mp (congrFun hβ0 0)).resolve_left hδ
            have hα1 : α 1 = 0 := congrFun hβ0 1
            have hα2 : α 2 = 0 := congrFun hβ0 2
            rw [← hα]; simp [hα0, hα1, hα2]
          have hmul_zero : ((eval uw).mapMatrix M_orig) *ᵥ β = 0 := by
            ext b
            have hzb : z (liftIdx (Sum.inr b)) = 0 := by
              fin_cases b
              · exact hz_p₀.1
              · exact hz_p₀.2.1
              · exact hz_p₀.2.2
            have hb_eq := congrFun hα (liftIdx (Sum.inr b))
            rw [hzb] at hb_eq
            simp only [show ![affLift uw, vtan 0, vtan 1] 2 = vtan 1 from rfl,
              Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              affLift_liftIdx] at hb_eq
            have hv0b : vtan 0 (liftIdx (Sum.inr b)) =
                (eval uw (jacW f').det)⁻¹ * eval uw (cramerVec f' 0 (Sum.inr b)) := by
              fin_cases b <;> rfl
            have hv1b : vtan 1 (liftIdx (Sum.inr b)) =
                (eval uw (jacW f').det)⁻¹ * eval uw (cramerVec f' 1 (Sum.inr b)) := by
              fin_cases b <;> rfl
            rw [hv0b, hv1b] at hb_eq
            simp only [mulVec, dotProduct, Fin.sum_univ_three, RingHom.mapMatrix_apply,
              Matrix.map_apply, M_orig, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              show ∀ x y w : MvPolynomial (Fin 2 ⊕ Fin 3) K, ![x, y, w] 2 = w from
                fun _ _ _ ↦ rfl,
              β, show ∀ x y w : K, ![x, y, w] 2 = w from fun _ _ _ ↦ rfl, eval_X, Pi.zero_apply]
            have hsc := congrArg (eval uw (jacW f').det * ·) hb_eq
            rw [mul_zero] at hsc
            field_simp [hδ] at hsc
            linear_combination hsc
          have hdet0 : ((eval uw).mapMatrix M_orig).det = 0 := by
            by_contra hne
            exact hβ_ne0 (Matrix.eq_zero_of_mulVec_eq_zero hne hmul_zero)
          rw [← RingHom.map_det] at hdet0
          rw [hdet0, mul_zero]
    exact ((isPrime_affIdeal hX').mem_or_mem hprod).resolve_left hdet_not
  let N := m + 2
  let w := jetW f' N
  let φN : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (Sum.elim MvPolynomial.X w)
  have hdet_jet : HasMinDeg (m + 4) (φN M_orig.det) :=
    (mem_affIdeal_iff_forall_jetW hX' hf' M_orig.det).mp hdet_mem N
  let Δ_N := φN (jacW f').det
  let M_jet : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) K) :=
    Matrix.of fun b col ↦ ![w b, pderiv 0 (w b), pderiv 1 (w b)] col
  have hdet_w : HasMinDeg (m + 3) M_jet.det := by
    let E : Fin 2 → Fin 3 → MvPolynomial (Fin 2) K := fun i b ↦
      Δ_N * pderiv i (w b) - φN (cramerVec f' i (Sum.inr b))
    have hE : ∀ i b, HasMinDeg (m + 3) (E i b) := fun i b ↦ hasMinDeg_cramerVec_jetW hf' N i b
    have hw_min2 : ∀ b, HasMinDeg 2 (w b) := fun b ↦ hasMinDeg_jetW_two hf' N b
    have hpw_min1 : ∀ i b, HasMinDeg 1 (pderiv i (w b)) := fun i b ↦ hasMinDeg_pderiv i (hw_min2 b)
    have hΔpw_min1 : ∀ i b, HasMinDeg 1 (Δ_N * pderiv i (w b)) := fun i b ↦ by
      simpa using hasMinDeg_mul (hasMinDeg_zero_left Δ_N) (hpw_min1 i b)
    have hcv_min1 : ∀ i b, HasMinDeg 1 (φN (cramerVec f' i (Sum.inr b))) := fun i b ↦ by
      have heq : φN (cramerVec f' i (Sum.inr b)) = Δ_N * pderiv i (w b) - E i b := by
        dsimp only [E]; ring
      rw [heq]
      exact hasMinDeg_sub (hΔpw_min1 i b) (hasMinDeg_mono (by omega) (hE i b))
    have htriple1 : ∀ b₀ b₁ b₂ : Fin 3, HasMinDeg (m + 4)
        (w b₀ * (Δ_N * pderiv 0 (w b₁)) * (Δ_N * pderiv 1 (w b₂)) -
          w b₀ * φN (cramerVec f' 0 (Sum.inr b₁)) * φN (cramerVec f' 1 (Sum.inr b₂))) :=
      fun b₀ b₁ b₂ ↦ hasMinDeg_mul3_sub (hΔpw_min1 0 b₁) (hΔpw_min1 1 b₂) (hw_min2 b₀)
        (hcv_min1 0 b₁) (by simpa using hasMinDeg_zero_right (m + 4)) (hE 0 b₁) (hE 1 b₂)
        (by omega) (by omega) (by omega)
    have hdiff_det1 : HasMinDeg (m + 4) (Δ_N ^ 2 * M_jet.det - φN M_orig.det) := by
      have hexp : Δ_N ^ 2 * M_jet.det - φN M_orig.det =
          (w 0 * (Δ_N * pderiv 0 (w 1)) * (Δ_N * pderiv 1 (w 2)) -
            w 0 * φN (cramerVec f' 0 (Sum.inr 1)) * φN (cramerVec f' 1 (Sum.inr 2))) -
          (w 0 * (Δ_N * pderiv 0 (w 2)) * (Δ_N * pderiv 1 (w 1)) -
            w 0 * φN (cramerVec f' 0 (Sum.inr 2)) * φN (cramerVec f' 1 (Sum.inr 1))) -
          (w 1 * (Δ_N * pderiv 0 (w 0)) * (Δ_N * pderiv 1 (w 2)) -
            w 1 * φN (cramerVec f' 0 (Sum.inr 0)) * φN (cramerVec f' 1 (Sum.inr 2))) +
          (w 1 * (Δ_N * pderiv 0 (w 2)) * (Δ_N * pderiv 1 (w 0)) -
            w 1 * φN (cramerVec f' 0 (Sum.inr 2)) * φN (cramerVec f' 1 (Sum.inr 0))) +
          (w 2 * (Δ_N * pderiv 0 (w 0)) * (Δ_N * pderiv 1 (w 1)) -
            w 2 * φN (cramerVec f' 0 (Sum.inr 0)) * φN (cramerVec f' 1 (Sum.inr 1))) -
          (w 2 * (Δ_N * pderiv 0 (w 1)) * (Δ_N * pderiv 1 (w 0)) -
            w 2 * φN (cramerVec f' 0 (Sum.inr 1)) * φN (cramerVec f' 1 (Sum.inr 0))) := by
        rw [show φN M_orig.det = φN.toRingHom M_orig.det from rfl,
          RingHom.map_det φN.toRingHom M_orig]
        simp only [Matrix.det_fin_three, RingHom.mapMatrix_apply, Matrix.map_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, M_jet, M_orig, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          show ∀ x y z : MvPolynomial (Fin 2) K, ![x, y, z] 2 = z from fun _ _ _ ↦ rfl,
          show ∀ x y z : MvPolynomial (Fin 2 ⊕ Fin 3) K, ![x, y, z] 2 = z from fun _ _ _ ↦ rfl,
          φN, aeval_X, Sum.elim_inr]
        ring
      rw [hexp]
      exact hasMinDeg_sub (hasMinDeg_add (hasMinDeg_add (hasMinDeg_sub (hasMinDeg_sub
        (htriple1 0 1 2) (htriple1 0 2 1)) (htriple1 1 0 2)) (htriple1 1 2 0)) (htriple1 2 0 1))
        (htriple1 2 1 0)
    have hΔ2_0 : eval 0 (Δ_N ^ 2) ≠ 0 := by
      have hev0 : eval 0 Δ_N = eval 0 (jacW f').det := by
        have hc := AlgHom.congr_fun
          (comp_aeval (Sum.elim MvPolynomial.X w) (aeval (0 : Fin 2 → K)))
          (jacW f').det
        simp only [AlgHom.comp_apply, aeval_eq_eval] at hc
        have hz : (fun k : Fin 2 ⊕ Fin 3 ↦ eval (0 : Fin 2 → K) (Sum.elim MvPolynomial.X w k)) =
            0 := by
          ext (i | c)
          · simp
          · exact (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_mono (by decide) (hw_min2 c))
        rwa [hz] at hc
      rw [map_pow, hev0, eval_zero_jacW_det hf', one_pow]; exact one_ne_zero
    have hprod_min : HasMinDeg (m + 4) (Δ_N ^ 2 * M_jet.det) := by
      rw [← sub_add_cancel (Δ_N ^ 2 * M_jet.det) (φN M_orig.det)]
      exact hasMinDeg_add hdiff_det1 hdet_jet
    exact hasMinDeg_mono (by omega) (hasMinDeg_of_eval_zero_ne_zero_mul hΔ2_0 hprod_min)
  let q₀ := quadJetW f' 0
  let q₁ := quadJetW f' 1
  let lead : Fin 3 → MvPolynomial (Fin 2) K := ![q₀, q₁, hm_poly]
  let M_lead : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) K) :=
    Matrix.of fun b col ↦ ![lead b, pderiv 0 (lead b), pderiv 1 (lead b)] col
  have hrem01 : ∀ b : Fin 2, HasMinDeg 3 (w ⟨b.1, by omega⟩ - quadJetW f' ⟨b.1, by omega⟩) :=
    fun b ↦ by
      let b3 : Fin 3 := ⟨b.1, by omega⟩
      rw [hasMinDeg_iff_homogeneousComponent]
      intro d hd; rw [map_sub]
      by_cases hd2 : d = 2
      · subst hd2
        rw [homogeneousComponent_two_jetW hf' (by dsimp only [N]; omega) b3,
          show quadJetW f' ⟨b.1, _⟩ = quadJetW f' b3 from rfl,
          MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_two_quadJetW f' b3),
          ite_eq_left rfl, sub_self]
      · rw [(hasMinDeg_iff_homogeneousComponent 2 _).mp (hasMinDeg_jetW_two hf' N b3) d (by omega),
          (hasMinDeg_iff_homogeneousComponent 2 _).mp
            (isHomogeneous_hasMinDeg (isHomogeneous_two_quadJetW f' b3)) d (by omega), sub_self]
  let degL : Fin 3 → ℕ := ![2, 2, m]
  have hw_deg : ∀ b : Fin 3, HasMinDeg (degL b) (w b) ∧ HasMinDeg (degL b) (lead b) ∧
      HasMinDeg (degL b + 1) (w b - lead b) := fun b ↦ by
    fin_cases b
    · exact ⟨hasMinDeg_jetW_two hf' N 0,
        isHomogeneous_hasMinDeg (isHomogeneous_two_quadJetW f' 0), hrem01 0⟩
    · exact ⟨hasMinDeg_jetW_two hf' N 1,
        isHomogeneous_hasMinDeg (isHomogeneous_two_quadJetW f' 1), hrem01 1⟩
    · dsimp [degL]
      have hr2 := hjet2 N (by dsimp only [N]; omega)
      have hl2 := isHomogeneous_hasMinDeg hhm_hom
      refine ⟨?_, hl2, hr2⟩
      rw [show w 2 = hm_poly + (w 2 - hm_poly) by abel]
      exact hasMinDeg_add hl2 (hasMinDeg_mono (by omega) hr2)
  have htriple2 : ∀ (b₀ b₁ b₂ : Fin 3), degL b₀ + degL b₁ + degL b₂ = m + 4 →
      1 ≤ degL b₁ → 1 ≤ degL b₂ →
      HasMinDeg (m + 3)
        (w b₀ * pderiv 0 (w b₁) * pderiv 1 (w b₂) -
          lead b₀ * pderiv 0 (lead b₁) * pderiv 1 (lead b₂)) :=
    fun b₀ b₁ b₂ hsum hb₁ hb₂ ↦ by
      have hp0_w := hasMinDeg_pderiv 0 (hw_deg b₁).1
      have hp1_w := hasMinDeg_pderiv 1 (hw_deg b₂).1
      have hp0_l := hasMinDeg_pderiv 0 (hw_deg b₁).2.1
      have hp0_d := hasMinDeg_pderiv 0 (hw_deg b₁).2.2
      have hp1_d := hasMinDeg_pderiv 1 (hw_deg b₂).2.2
      rw [map_sub] at hp0_d hp1_d
      exact hasMinDeg_mul3_sub hp0_w hp1_w (hw_deg b₀).2.1 hp0_l
        (hw_deg b₀).2.2 hp0_d hp1_d (by omega) (by omega) (by omega)
  have hM_lead_min : HasMinDeg (m + 3) M_lead.det := by
    have hdiff2 : HasMinDeg (m + 3) (M_jet.det - M_lead.det) := by
      have hexp : M_jet.det - M_lead.det =
          (w 0 * pderiv 0 (w 1) * pderiv 1 (w 2) - lead 0 * pderiv 0 (lead 1) * pderiv 1 (lead 2)) -
          (w 0 * pderiv 0 (w 2) * pderiv 1 (w 1) - lead 0 * pderiv 0 (lead 2) * pderiv 1 (lead 1)) -
          (w 1 * pderiv 0 (w 0) * pderiv 1 (w 2) - lead 1 * pderiv 0 (lead 0) * pderiv 1 (lead 2)) +
          (w 1 * pderiv 0 (w 2) * pderiv 1 (w 0) - lead 1 * pderiv 0 (lead 2) * pderiv 1 (lead 0)) +
          (w 2 * pderiv 0 (w 0) * pderiv 1 (w 1) - lead 2 * pderiv 0 (lead 0) * pderiv 1 (lead 1)) -
          (w 2 * pderiv 0 (w 1) * pderiv 1 (w 0) -
            lead 2 * pderiv 0 (lead 1) * pderiv 1 (lead 0)) := by
        simp only [Matrix.det_fin_three, M_jet, M_lead, of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one,
          show ∀ x y z : MvPolynomial (Fin 2) K, ![x, y, z] 2 = z from fun _ _ _ ↦ rfl]
        ring
      rw [hexp]
      have hd0 : degL 0 = 2 := rfl
      have hd1 : degL 1 = 2 := rfl
      have hd2 : degL 2 = m := rfl
      exact hasMinDeg_sub (hasMinDeg_add (hasMinDeg_add (hasMinDeg_sub (hasMinDeg_sub
        (htriple2 0 1 2 (by omega) (by omega) (by omega))
        (htriple2 0 2 1 (by omega) (by omega) (by omega)))
        (htriple2 1 0 2 (by omega) (by omega) (by omega)))
        (htriple2 1 2 0 (by omega) (by omega) (by omega)))
        (htriple2 2 0 1 (by omega) (by omega) (by omega)))
        (htriple2 2 1 0 (by omega) (by omega) (by omega))
    rw [show M_lead.det = M_jet.det - (M_jet.det - M_lead.det) by abel]
    exact hasMinDeg_sub hdet_w hdiff2
  have hM_lead_hom : M_lead.det.IsHomogeneous (m + 2) := by
    have hq₀_h := isHomogeneous_two_quadJetW f' 0
    have hq₁_h := isHomogeneous_two_quadJetW f' 1
    have hpq₀ := fun i ↦ isHomogeneous_pderiv_of_pos (by decide) i hq₀_h
    have hpq₁ := fun i ↦ isHomogeneous_pderiv_of_pos (by decide) i hq₁_h
    have hph := fun i ↦ isHomogeneous_pderiv_of_pos (by omega) i hhm_hom
    have ht1 : (q₀ * pderiv 0 q₁ * pderiv 1 hm_poly).IsHomogeneous (m + 2) := by
      simpa [show 2 + 1 + (m - 1) = m + 2 by omega] using (hq₀_h.mul (hpq₁ 0)).mul (hph 1)
    have ht2 : (q₀ * pderiv 0 hm_poly * pderiv 1 q₁).IsHomogeneous (m + 2) := by
      simpa [show 2 + (m - 1) + 1 = m + 2 by omega] using (hq₀_h.mul (hph 0)).mul (hpq₁ 1)
    have ht3 : (q₁ * pderiv 0 q₀ * pderiv 1 hm_poly).IsHomogeneous (m + 2) := by
      simpa [show 2 + 1 + (m - 1) = m + 2 by omega] using (hq₁_h.mul (hpq₀ 0)).mul (hph 1)
    have ht4 : (q₁ * pderiv 0 hm_poly * pderiv 1 q₀).IsHomogeneous (m + 2) := by
      simpa [show 2 + (m - 1) + 1 = m + 2 by omega] using (hq₁_h.mul (hph 0)).mul (hpq₀ 1)
    have ht5 : (hm_poly * pderiv 0 q₀ * pderiv 1 q₁).IsHomogeneous (m + 2) := by
      simpa [show m + 1 + 1 = m + 2 by omega] using (hhm_hom.mul (hpq₀ 0)).mul (hpq₁ 1)
    have ht6 : (hm_poly * pderiv 0 q₁ * pderiv 1 q₀).IsHomogeneous (m + 2) := by
      simpa [show m + 1 + 1 = m + 2 by omega] using (hhm_hom.mul (hpq₁ 0)).mul (hpq₀ 1)
    have hexp : M_lead.det =
        q₀ * pderiv 0 q₁ * pderiv 1 hm_poly - q₀ * pderiv 0 hm_poly * pderiv 1 q₁ -
        q₁ * pderiv 0 q₀ * pderiv 1 hm_poly + q₁ * pderiv 0 hm_poly * pderiv 1 q₀ +
        hm_poly * pderiv 0 q₀ * pderiv 1 q₁ - hm_poly * pderiv 0 q₁ * pderiv 1 q₀ := by
      simp only [Matrix.det_fin_three, M_lead, lead, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        show ∀ x y z : MvPolynomial (Fin 2) K, ![x, y, z] 2 = z from fun _ _ _ ↦ rfl]
      ring
    rw [hexp]
    exact ((((ht1.sub ht2).sub ht3).add ht4).add ht5).sub ht6
  have hM_lead_zero : M_lead.det = 0 := by
    have h0 := (hasMinDeg_iff_homogeneousComponent (m + 3) M_lead.det).mp hM_lead_min (m + 2)
      (by omega)
    rwa [MvPolynomial.homogeneousComponent_of_mem hM_lead_hom, ite_eq_left rfl] at h0
  let J := pderiv 0 q₀ * pderiv 1 q₁ - pderiv 1 q₀ * pderiv 0 q₁
  have hJ_zero : J = 0 := by
    have he0 := euler_homogeneous_two (isHomogeneous_two_quadJetW f' 0)
    have he1 := euler_homogeneous_two (isHomogeneous_two_quadJetW f' 1)
    have he2 := euler_homogeneous_two hhm_hom
    simp only [Nat.cast_ofNat] at he0 he1
    have hdet_exp : q₀ * (pderiv 0 q₁ * pderiv 1 hm_poly - pderiv 1 q₁ * pderiv 0 hm_poly) -
        pderiv 0 q₀ * (q₁ * pderiv 1 hm_poly - pderiv 1 q₁ * hm_poly) +
        pderiv 1 q₀ * (q₁ * pderiv 0 hm_poly - pderiv 0 q₁ * hm_poly) = 0 := by
      rw [← hM_lead_zero]
      simp only [Matrix.det_fin_three, M_lead, lead, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        show ∀ x y z : MvPolynomial (Fin 2) K, ![x, y, z] 2 = z from fun _ _ _ ↦ rfl]
      ring
    have hprod0 : (C 2 - C (m : K)) * hm_poly * J = 0 := by
      dsimp only [J, q₀, q₁] at he0 he1 hdet_exp ⊢
      linear_combination C 2 * hdet_exp +
        (pderiv 0 q₁ * pderiv 1 hm_poly - pderiv 1 q₁ * pderiv 0 hm_poly) * he0 -
        (pderiv 0 q₀ * pderiv 1 hm_poly - pderiv 1 q₀ * pderiv 0 hm_poly) * he1 +
        (pderiv 0 q₀ * pderiv 1 q₁ - pderiv 1 q₀ * pderiv 0 q₁) * he2
    have hm_ne2 : C 2 - C (m : K) ≠ (0 : MvPolynomial (Fin 2) K) := fun hc ↦ by
      have h2m : (2 : K) = (m : K) := sub_eq_zero.mp <| by
        simpa using congrArg (eval (0 : Fin 2 → K)) hc
      have : 2 = m := Nat.cast_injective h2m
      omega
    exact (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hm_ne2 hhm_ne)
  let a₀ := 2⁻¹ * eval 0 (pderiv 0 (pderiv 0 q₀))
  let b₀ := eval 0 (pderiv 0 (pderiv 1 q₀))
  let c₀ := 2⁻¹ * eval 0 (pderiv 1 (pderiv 1 q₀))
  let a₁ := 2⁻¹ * eval 0 (pderiv 0 (pderiv 0 q₁))
  let b₁ := eval 0 (pderiv 0 (pderiv 1 q₁))
  let c₁ := 2⁻¹ * eval 0 (pderiv 1 (pderiv 1 q₁))
  have hq₀_eq : q₀ = C a₀ * MvPolynomial.X 0 ^ 2 + C b₀ * MvPolynomial.X 0 * MvPolynomial.X 1 +
      C c₀ * MvPolynomial.X 1 ^ 2 :=
    eq_quadForm_of_isHomogeneous_two (isHomogeneous_two_quadJetW f' 0)
  have hq₁_eq : q₁ = C a₁ * MvPolynomial.X 0 ^ 2 + C b₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
      C c₁ * MvPolynomial.X 1 ^ 2 :=
    eq_quadForm_of_isHomogeneous_two (isHomogeneous_two_quadJetW f' 1)
  have hJ_exp : J = C (2 * (a₀ * b₁ - b₀ * a₁)) * MvPolynomial.X 0 ^ 2 +
      C (4 * (a₀ * c₁ - c₀ * a₁)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      C (2 * (b₀ * c₁ - c₀ * b₁)) * MvPolynomial.X 1 ^ 2 := by
    dsimp only [J]
    rw [hq₀_eq, hq₁_eq]
    simp only [pow_two, map_add, pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply,
      Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, map_mul, map_sub, map_ofNat]
    ring
  have h4ne : (4 : K) ≠ 0 := by norm_num
  have hab : a₀ * b₁ - b₀ * a₁ = 0 := by
    have h := congrArg (fun P ↦ eval 0 (pderiv 0 (pderiv 0 P))) (hJ_exp.symm.trans hJ_zero)
    simp only [map_add, pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply, Fin.isValue,
      one_ne_zero, ↓reduceIte, pow_two, eval_mul, eval_C, eval_X, Pi.zero_apply,
      map_one, map_zero] at h
    exact (mul_eq_zero.mp
      (by linear_combination h : 4 * (a₀ * b₁ - b₀ * a₁) = 0)).resolve_left h4ne
  have hac : a₀ * c₁ - c₀ * a₁ = 0 := by
    have h := congrArg (fun P ↦ eval 0 (pderiv 0 (pderiv 1 P))) (hJ_exp.symm.trans hJ_zero)
    simp only [map_add, pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply, Fin.isValue,
      one_ne_zero, zero_ne_one, ↓reduceIte, pow_two, eval_mul, eval_C, eval_X,
      Pi.zero_apply, map_one, map_zero] at h
    exact (mul_eq_zero.mp
      (by linear_combination h : 4 * (a₀ * c₁ - c₀ * a₁) = 0)).resolve_left h4ne
  have hbc : b₀ * c₁ - c₀ * b₁ = 0 := by
    have h := congrArg (fun P ↦ eval 0 (pderiv 1 (pderiv 1 P))) (hJ_exp.symm.trans hJ_zero)
    simp only [map_add, pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte, pow_two, eval_mul, eval_C, eval_X, Pi.zero_apply,
      map_one, map_zero] at h
    exact (mul_eq_zero.mp
      (by linear_combination h : 4 * (b₀ * c₁ - c₀ * b₁) = 0)).resolve_left h4ne
  have hdep : ∀ (r₀ r₁ : K), r₀ • q₀ + r₁ • q₁ = 0 → r₀ = 0 ∧ r₁ = 0 := fun r₀ r₁ hr ↦ by
    have h := Fintype.linearIndependent_iff.mp hli01 ![r₀, r₁]
      (by rw [Fin.sum_univ_two]; exact hr)
    exact ⟨h 0, h 1⟩
  have hC_comb : ∀ x y z w : K, x * y + z * w = 0 → C x * C y + C z * C w =
      (0 : MvPolynomial (Fin 2) K) := fun x y z w h ↦ by
    rw [← map_mul, ← map_mul, ← map_add, h, map_zero]
  by_cases ha₀ : a₀ ≠ 0
  · refine ha₀ (hdep (-a₁) a₀ ?_).2
    rw [hq₀_eq, hq₁_eq, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    have h0 := hC_comb (-a₁) a₀ a₀ a₁ (by ring)
    have h1 := hC_comb (-a₁) b₀ a₀ b₁ (by linear_combination hab)
    have h2 := hC_comb (-a₁) c₀ a₀ c₁ (by linear_combination hac)
    linear_combination h0 * MvPolynomial.X 0 ^ 2 + h1 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      h2 * MvPolynomial.X 1 ^ 2
  · push Not at ha₀
    by_cases hb₀ : b₀ ≠ 0
    · refine hb₀ (hdep (-b₁) b₀ ?_).2
      rw [hq₀_eq, hq₁_eq, ha₀, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      have h0 : C b₀ * C a₁ = (0 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, show b₀ * a₁ = 0 by linear_combination -hab + b₁ * ha₀, map_zero]
      have h1 := hC_comb (-b₁) b₀ b₀ b₁ (by ring)
      have h2 := hC_comb (-b₁) c₀ b₀ c₁ (by linear_combination hbc)
      simp only [map_zero, zero_mul, zero_add]
      linear_combination h0 * MvPolynomial.X 0 ^ 2 + h1 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        h2 * MvPolynomial.X 1 ^ 2
    · push Not at hb₀
      have hc₀ : c₀ ≠ 0 := fun hc0 ↦ by
        have hq0_zero : q₀ = 0 := by simp [hq₀_eq, ha₀, hb₀, hc0]
        exact one_ne_zero (hdep 1 0 (by simp [hq0_zero])).1
      refine hc₀ (hdep (-c₁) c₀ ?_).2
      rw [hq₀_eq, hq₁_eq, ha₀, hb₀, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      have h0 : C c₀ * C a₁ = (0 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, show c₀ * a₁ = 0 by linear_combination -hac + c₁ * ha₀, map_zero]
      have h1 : C c₀ * C b₁ = (0 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, show c₀ * b₁ = 0 by linear_combination -hbc + c₁ * hb₀, map_zero]
      have h2 := hC_comb (-c₁) c₀ c₀ c₁ (by ring)
      simp only [map_zero, zero_mul, zero_add]
      linear_combination h0 * MvPolynomial.X 0 ^ 2 + h1 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        h2 * MvPolynomial.X 1 ^ 2

private lemma eval_zero_pderiv_inl_cramerVec_eq_quadJetW {K : Type*} [Field K]
    {X : Set (ℙ K (Fin 6 → K))} {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K}
    (hf : IsLocalImplicitFrame K X f) (k i : Fin 2) (c : Fin 3) :
    eval 0 (pderiv (Sum.inl k) (cramerVec f i (Sum.inr c))) =
      eval 0 (pderiv k (pderiv i (quadJetW f c))) := by
  rw [eval_zero_pderiv_inl_cramerVec_inr hf k i c]
  let g0 := aeval (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K)) (f c)
  have hg0_min : HasMinDeg 2 g0 := by
    have h := hasMinDeg_neg (hasMinDeg_jetW_two hf 1 c)
    rw [jetW_succ, jetW_zero, show (0 : Fin 3 → MvPolynomial (Fin 2) K) c = 0 from rfl,
      zero_sub, neg_neg] at h
    exact h
  have hrem3 : HasMinDeg 3 (g0 - MvPolynomial.homogeneousComponent 2 g0) := by
    rw [hasMinDeg_iff_homogeneousComponent]
    intro d hd; rw [map_sub]
    by_cases hd2 : d = 2
    · subst hd2
      ext s; simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> simp
    · rw [(hasMinDeg_iff_homogeneousComponent 2 g0).mp hg0_min d (by omega), zero_sub,
        neg_eq_zero]
      exact (hasMinDeg_iff_homogeneousComponent 2 _).mp
        (isHomogeneous_hasMinDeg (MvPolynomial.homogeneousComponent_isHomogeneous 2 g0)) d
        (by omega)
  have hp2_rem : eval 0 (pderiv k (pderiv i (g0 - MvPolynomial.homogeneousComponent 2 g0))) = 0 :=
    (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_pderiv k (hasMinDeg_pderiv i hrem3))
  rw [map_sub, map_sub, map_sub] at hp2_rem
  have hp2_eq : eval 0 (pderiv k (pderiv i (MvPolynomial.homogeneousComponent 2 g0))) =
      eval 0 (pderiv k (pderiv i g0)) := (sub_eq_zero.mp hp2_rem).symm
  have hqj : quadJetW f c = -MvPolynomial.homogeneousComponent 2 g0 := rfl
  rw [hqj, map_neg, map_neg, map_neg, hp2_eq]
  have hp_g0 : pderiv k (pderiv i g0) =
      aeval (Sum.elim MvPolynomial.X 0) (pderiv (Sum.inl k) (pderiv (Sum.inl i) (f c))) := by
    have hp0 : ∀ (j : Fin 2) (H : MvPolynomial (Fin 2 ⊕ Fin 3) K),
        pderiv j (aeval (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K)) H) =
          aeval (Sum.elim MvPolynomial.X 0) (pderiv (Sum.inl j) H) :=
      fun j H ↦ by simpa using pderiv_aeval_sum_elim (0 : Fin 3 → MvPolynomial (Fin 2) K) j H
    dsimp only [g0]; rw [hp0, hp0]
  rw [hp_g0]
  have hfn := AlgHom.congr_fun
    (comp_aeval (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K))
      (aeval (0 : Fin 2 → K)))
    (pderiv (Sum.inl k) (pderiv (Sum.inl i) (f c)))
  simp only [AlgHom.comp_apply, aeval_eq_eval] at hfn
  have hz : (fun m : Fin 2 ⊕ Fin 3 ↦ eval (0 : Fin 2 → K)
      (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K) m)) = 0 := by
    ext (_ | _) <;> simp
  rw [hz] at hfn; rw [hfn]

private lemma eq_C_mul_of_homog_wronskian_zero {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {h₁ h₂ : MvPolynomial (Fin 2) K} (hh₁ : h₁.IsHomogeneous d) (hh₂ : h₂.IsHomogeneous d)
    (hh₁_ne : h₁ ≠ 0) (hwron : h₁ * pderiv 0 h₂ = h₂ * pderiv 0 h₁) :
    ∃ c : K, h₂ = C c * h₁ := by
  classical
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.X, 1]
  have hψ_inj : ∀ {P : MvPolynomial (Fin 2) K}, P.IsHomogeneous d → ψ P = 0 → P = 0 := by
    intro P hP hψ0
    ext s
    have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
    rw [hz0]
    by_contra hs0
    have hsum : s 0 + s 1 = d := by
      have hd := hP hs0
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
      simpa using hd
    have hcoeff : (ψ P).coeff (s 0) = P.coeff s := by
      rw [show (ψ P).coeff (s 0) = Polynomial.lcoeff K (s 0) (ψ P) from rfl]
      conv_lhs => rw [P.as_sum, map_sum, map_sum]
      rw [Finset.sum_eq_single s]
      · rw [Polynomial.lcoeff_apply, aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro t ht hts
        have ht_sum : t 0 + t 1 = d := by
          have hd := hP (mem_support_iff.mp ht)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
          simpa using hd
        have ht0_ne : s 0 ≠ t 0 := fun heq0 ↦ hts <| Finsupp.ext fun i ↦ by
          fin_cases i <;> (dsimp; omega)
        rw [Polynomial.lcoeff_apply, aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ht0_ne]
      · intro hnot; exact (hnot (mem_support_iff.mpr hs0)).elim
    rw [hψ0, Polynomial.coeff_zero] at hcoeff
    exact hs0 hcoeff.symm
  have hψ_deriv : ∀ P : MvPolynomial (Fin 2) K, (ψ P).derivative = ψ (pderiv 0 P) := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
      fin_cases i <;> simp [ψ, pderiv_X]
  have hlc_deriv : ∀ {p : Polynomial K}, p ≠ 0 → 0 < p.natDegree →
      p.derivative.leadingCoeff = p.leadingCoeff * (p.natDegree : K) := by
    intro p hp0 hp_pos
    have hcoeff_top : p.derivative.coeff (p.natDegree - 1) =
        p.leadingCoeff * (p.natDegree : K) := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp_pos, Polynomial.leadingCoeff,
        Nat.cast_sub hp_pos]
      simp
    have hc_ne : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
      rw [hcoeff_top]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos))
    have hdeg_eq : p.derivative.natDegree = p.natDegree - 1 := le_antisymm
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 1), zero_mul])
      (Polynomial.le_natDegree_of_ne_zero hc_ne)
    rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]
  have hdeg_eq_of_wron : ∀ {p q : Polynomial K}, p ≠ 0 → q ≠ 0 →
      p * q.derivative = q * p.derivative → p.natDegree = q.natDegree := by
    intro p q hp0 hq0 hpq
    by_cases hdp : p.natDegree = 0
    · have hp_der0 : p.derivative = 0 := Polynomial.derivative_of_natDegree_zero hdp
      rw [hp_der0, mul_zero] at hpq
      have hq_der0 : q.derivative = 0 := (mul_eq_zero.mp hpq).resolve_left hp0
      rw [hdp, Polynomial.derivative_eq_zero.mp hq_der0]
    · have hdq : q.natDegree ≠ 0 := fun hdq0 ↦ by
        rw [Polynomial.derivative_of_natDegree_zero hdq0, mul_zero, eq_comm] at hpq
        exact hdp (Polynomial.derivative_eq_zero.mp ((mul_eq_zero.mp hpq).resolve_left hq0))
      have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hdp
      have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero hdq
      have hlc_p := hlc_deriv hp0 hp_pos
      have hlc_q := hlc_deriv hq0 hq_pos
      have hlc_eq := congrArg Polynomial.leadingCoeff hpq
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlc_p, hlc_q] at hlc_eq
      have hprod_ne : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
        mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
          (Polynomial.leadingCoeff_ne_zero.mpr hq0)
      have hcast : (q.natDegree : K) = (p.natDegree : K) := mul_left_cancel₀ hprod_ne
        (by linear_combination hlc_eq)
      exact (Nat.cast_injective hcast).symm
  let p := ψ h₁
  let q := ψ h₂
  have hp_ne : p ≠ 0 := fun h0 ↦ hh₁_ne (hψ_inj hh₁ h0)
  have hpq_wron : p * q.derivative = q * p.derivative := by
    dsimp only [p, q]
    rw [hψ_deriv, hψ_deriv, ← map_mul, ← map_mul, hwron]
  by_cases hq_ne : q = 0
  · exact ⟨0, by rw [map_zero, zero_mul]; exact hψ_inj hh₂ hq_ne⟩
  · have hdeg_pq : p.natDegree = q.natDegree := hdeg_eq_of_wron hp_ne hq_ne hpq_wron
    let c : K := q.leadingCoeff / p.leadingCoeff
    let q_rem : Polynomial K := q - Polynomial.C c * p
    have hrem_zero : q_rem = 0 := by
      by_contra hrem_ne
      have hwron_rem : p * q_rem.derivative = q_rem * p.derivative := by
        dsimp only [q_rem]
        rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
        linear_combination hpq_wron
      have hdeg_rem : p.natDegree = q_rem.natDegree :=
        hdeg_eq_of_wron hp_ne hrem_ne hwron_rem
      have hcoeff0 : q_rem.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, ← hdeg_rem, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          hdeg_pq, ← Polynomial.leadingCoeff]
        have hp_lc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
        rw [← hdeg_pq, ← Polynomial.leadingCoeff]
        dsimp only [c]; field_simp [hp_lc]; ring
      exact (Polynomial.leadingCoeff_ne_zero.mpr hrem_ne) hcoeff0
    refine ⟨c, sub_eq_zero.mp (hψ_inj (hh₂.sub (hh₁.C_mul c)) ?_)⟩
    simpa [q_rem, p, q] using hrem_zero

private lemma tangent_minors_mem_affIdeal {K : Type*} [Field K]
    {X₁ : Set (ℙ K (Fin 6 → K))} (hX₁ : IsNormalizedSeveriAtOrigin K X₁)
    (r : K) (Δ : MvPolynomial (Fin 2 ⊕ Fin 3) K)
    (Y : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K)
    (CV : Fin 2 → Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K)
    (hΔ_not : Δ ∉ affIdeal K X₁)
    (hΔ0 : eval 0 Δ = 1)
    (hY0 : ∀ b : Fin 3, eval 0 (Y b) = 0)
    (hpY0 : ∀ (k : Fin 2) (b : Fin 3), eval 0 (pderiv (Sum.inl k) (Y b)) = 0)
    (hCV0 : ∀ (i : Fin 2) (b : Fin 3), eval 0 (CV i b) = 0)
    (hdCV_12 : ∀ (k i : Fin 2),
      eval 0 (pderiv (Sum.inl k) (CV i 1)) = 0 ∧
      eval 0 (pderiv (Sum.inl k) (CV i 2)) = 0)
    (hdCV_0 : ∀ k i : Fin 2,
      eval 0 (pderiv (Sum.inl k) (CV i 0)) = if k = i then 0 else 1)
    (htan_rel : ∀ {uw : Fin 2 ⊕ Fin 3 → K}, uw ∈ affChart X₁ → eval uw Δ ≠ 0 →
      ∀ {z : Fin 6 → K},
        z ∈ Projectivization.affineTangentSpace X₁
          (Projectivization.mk K (affLift uw) (affLift_ne_zero uw)) →
        (![z 0, z 1, z 2] = 0 → z = 0) ∧
        ∀ b : Fin 3,
          z 0 * eval uw (Δ * Y b - MvPolynomial.X (Sum.inl 0) * CV 0 b -
            MvPolynomial.X (Sum.inl 1) * CV 1 b) +
          z 1 * eval uw (CV 0 b) + z 2 * eval uw (CV 1 b) =
            eval uw Δ * (![z 3, z 4, z 5 - r * z 4] b)) :
    let A : Fin 3 → Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K := fun b j ↦
      ![Δ * Y b - MvPolynomial.X (Sum.inl 0) * CV 0 b - MvPolynomial.X (Sum.inl 1) * CV 1 b,
        CV 0 b, CV 1 b] j
    (A 1 0 * A 2 1 - A 1 1 * A 2 0) ∈ affIdeal K X₁ ∧
      (A 1 0 * A 2 2 - A 1 2 * A 2 0) ∈ affIdeal K X₁ := by
  intro A
  let Q₀ : MvPolynomial (Fin 2 ⊕ Fin 3) K := A 1 0 * A 2 1 - A 1 1 * A 2 0
  let Q₁ : MvPolynomial (Fin 2 ⊕ Fin 3) K := A 1 0 * A 2 2 - A 1 2 * A 2 0
  have hA_zero : ∀ b j : Fin 3, eval 0 (A b j) = 0 := fun b j ↦ by
    fin_cases j
    · dsimp
      have hA0_eq : A b 0 = Δ * Y b - MvPolynomial.X (Sum.inl 0) * CV 0 b -
          MvPolynomial.X (Sum.inl 1) * CV 1 b := rfl
      rw [hA0_eq, eval_sub, eval_sub, eval_mul, eval_mul, eval_mul, hY0 b, hCV0 0 b, hCV0 1 b,
        mul_zero, mul_zero, mul_zero, sub_zero, sub_zero]
    · exact hCV0 0 b
    · exact hCV0 1 b
  have hdA_col0 : ∀ (k : Fin 2) (b : Fin 3), eval 0 (pderiv (Sum.inl k) (A b 0)) = 0 :=
    fun k b ↦ by
      have hA0_eq : A b 0 = Δ * Y b - MvPolynomial.X (Sum.inl 0) * CV 0 b -
          MvPolynomial.X (Sum.inl 1) * CV 1 b := rfl
      rw [hA0_eq, (pderiv (Sum.inl k)).map_sub, (pderiv (Sum.inl k)).map_sub,
        pderiv_mul, pderiv_mul, pderiv_mul, eval_sub, eval_sub, eval_add,
        eval_add, eval_add, eval_mul, eval_mul, eval_mul, eval_mul, eval_mul, eval_mul,
        hY0 b, hpY0 k b, hCV0 0 b, hCV0 1 b, eval_X, eval_X, Pi.zero_apply, Pi.zero_apply]
      ring
  have hp_mul3 : ∀ (k : Fin 2) (x y z : MvPolynomial (Fin 2 ⊕ Fin 3) K),
      eval 0 (pderiv (Sum.inl k) (x * y * z)) =
        eval 0 (pderiv (Sum.inl k) x) * eval 0 y * eval 0 z +
        eval 0 x * eval 0 (pderiv (Sum.inl k) y) * eval 0 z +
        eval 0 x * eval 0 y * eval 0 (pderiv (Sum.inl k) z) := fun k x y z ↦ by
    simp only [pderiv_mul, map_add, eval_mul]; ring
  have hd0_vals : eval 0 (pderiv (Sum.inl 0) (A 0 0)) = 0 ∧
      eval 0 (pderiv (Sum.inl 0) (A 1 0)) = 0 ∧ eval 0 (pderiv (Sum.inl 0) (A 2 0)) = 0 ∧
      eval 0 (pderiv (Sum.inl 0) (A 0 1)) = 0 ∧ eval 0 (pderiv (Sum.inl 0) (A 0 2)) = 1 ∧
      eval 0 (pderiv (Sum.inl 0) (A 1 1)) = 0 ∧ eval 0 (pderiv (Sum.inl 0) (A 1 2)) = 0 ∧
      eval 0 (pderiv (Sum.inl 0) (A 2 1)) = 0 ∧ eval 0 (pderiv (Sum.inl 0) (A 2 2)) = 0 :=
    ⟨hdA_col0 0 0, hdA_col0 0 1, hdA_col0 0 2, hdCV_0 0 0, hdCV_0 0 1,
      (hdCV_12 0 0).1, (hdCV_12 0 1).1, (hdCV_12 0 0).2, (hdCV_12 0 1).2⟩
  have hd1_vals : eval 0 (pderiv (Sum.inl 1) (A 0 0)) = 0 ∧
      eval 0 (pderiv (Sum.inl 1) (A 1 0)) = 0 ∧ eval 0 (pderiv (Sum.inl 1) (A 2 0)) = 0 ∧
      eval 0 (pderiv (Sum.inl 1) (A 0 1)) = 1 ∧ eval 0 (pderiv (Sum.inl 1) (A 0 2)) = 0 ∧
      eval 0 (pderiv (Sum.inl 1) (A 1 1)) = 0 ∧ eval 0 (pderiv (Sum.inl 1) (A 1 2)) = 0 ∧
      eval 0 (pderiv (Sum.inl 1) (A 2 1)) = 0 ∧ eval 0 (pderiv (Sum.inl 1) (A 2 2)) = 0 :=
    ⟨hdA_col0 1 0, hdA_col0 1 1, hdA_col0 1 2, hdCV_0 1 0, hdCV_0 1 1,
      (hdCV_12 1 0).1, (hdCV_12 1 1).1, (hdCV_12 1 0).2, (hdCV_12 1 1).2⟩
  have hprod_van : ∀ {uw' : Fin 2 ⊕ Fin 3 → K}, uw' ∈ affChart X₁ → eval uw' Δ ≠ 0 →
      eval uw' Q₀ = 0 ∧ eval uw' Q₁ = 0 := by
    intro uw' huw' hδ'
    let m' : Fin 3 → Fin 3 → K := fun b j ↦ eval uw' (A b j)
    let B : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2 ⊕ Fin 3) K) :=
      Matrix.of fun b j ↦ Δ * C (m' b j) - C (eval uw' Δ) * A b j
    have hB_mem : B.det ∈ affIdeal K X₁ := by
      have hmul : Δ * B.det ∈ affIdeal K X₁ :=
        MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
          rw [aeval_eq_eval, eval_mul]
          by_cases hδ : eval uw Δ = 0
          · simp [hδ]
          · let pu := Projectivization.mk K (affLift uw) (affLift_ne_zero uw)
            let pu' := Projectivization.mk K (affLift uw') (affLift_ne_zero uw')
            have hpuX : pu ∈ X₁ :=
              (Projectivization.mem_affineCone_iff_mk_mem (affLift_ne_zero uw)).mp huw
            have hpu'X : pu' ∈ X₁ :=
              (Projectivization.mem_affineCone_iff_mk_mem (affLift_ne_zero uw')).mp huw'
            have hinf_pos := one_le_finrank_inf_affineTangentSpace hX₁.1 hpuX hpu'X
            have hne_bot : (Projectivization.affineTangentSpace X₁ pu ⊓
                Projectivization.affineTangentSpace X₁ pu') ≠ ⊥ := fun hb ↦ by
              rw [hb, finrank_bot] at hinf_pos; omega
            obtain ⟨z, hz_mem, hz_ne0⟩ : ∃ z ∈ Projectivization.affineTangentSpace X₁ pu ⊓
                Projectivization.affineTangentSpace X₁ pu', z ≠ 0 := by
              by_contra hall0; push Not at hall0
              exact hne_bot (eq_bot_iff.mpr fun x hx ↦ hall0 x hx)
            have hrel_u := htan_rel huw hδ hz_mem.1
            have hrel_u' := htan_rel huw' hδ' hz_mem.2
            let z012 : Fin 3 → K := ![z 0, z 1, z 2]
            have hz012_ne : z012 ≠ 0 := fun h0 ↦ hz_ne0 (hrel_u.1 h0)
            have hmul0 : ((eval uw).mapMatrix B) *ᵥ z012 = 0 := by
              ext b
              simp only [mulVec, dotProduct, Fin.sum_univ_three, RingHom.mapMatrix_apply,
                Matrix.map_apply, B, of_apply, z012, m', Matrix.cons_val_zero,
                Matrix.cons_val_one,
                show ∀ x y w : K, ![x, y, w] 2 = w from fun _ _ _ ↦ rfl,
                map_sub, map_mul, eval_C, Pi.zero_apply]
              have hA0 : A b 0 = Δ * Y b - MvPolynomial.X (Sum.inl 0) * CV 0 b -
                  MvPolynomial.X (Sum.inl 1) * CV 1 b := rfl
              have hA1 : A b 1 = CV 0 b := rfl
              have hA2 : A b 2 = CV 1 b := rfl
              rw [hA0, hA1, hA2]
              linear_combination eval uw Δ * (hrel_u'.2 b) - eval uw' Δ * (hrel_u.2 b)
            have hdet0 : ((eval uw).mapMatrix B).det = 0 := by
              by_contra hne
              exact hz012_ne (Matrix.eq_zero_of_mulVec_eq_zero hne hmul0)
            rw [← RingHom.map_det] at hdet0; rw [hdet0, mul_zero]
      exact ((isPrime_affIdeal hX₁).mem_or_mem hmul).resolve_left hΔ_not
    have hB_zero : ∀ b j : Fin 3, eval 0 (B b j) = m' b j := fun b j ↦ by
      have hB_eq : B b j = Δ * C (m' b j) - C (eval uw' Δ) * A b j := rfl
      rw [hB_eq, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hΔ0, hA_zero b j,
        one_mul, mul_zero, sub_zero]
    have hm'_det0 : (Matrix.of m').det = 0 := by
      have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hB_mem 0 (zero_mem_affChart hX₁)
      rw [aeval_eq_eval, RingHom.map_det] at h0
      have hmat : (eval 0).mapMatrix B = Matrix.of m' := by
        ext b j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, hB_zero]; rfl
      rwa [hmat] at h0
    have hpB : ∀ (k : Fin 2) (b j : Fin 3),
        eval 0 (pderiv (Sum.inl k) (B b j)) =
          eval 0 (pderiv (Sum.inl k) Δ) * m' b j -
            eval uw' Δ * eval 0 (pderiv (Sum.inl k) (A b j)) := fun k b j ↦ by
      have hB_eq : B b j = Δ * C (m' b j) - C (eval uw' Δ) * A b j := rfl
      have hc1 : pderiv (Sum.inl k) (C (m' b j) : MvPolynomial (Fin 2 ⊕ Fin 3) K) = 0 := pderiv_C
      have hc2 : pderiv (Sum.inl k) (C (eval uw' Δ) : MvPolynomial (Fin 2 ⊕ Fin 3) K) = 0 :=
        pderiv_C
      rw [hB_eq, (pderiv (Sum.inl k)).map_sub, pderiv_mul, hc1, mul_zero, add_zero, pderiv_mul,
        hc2, zero_mul, zero_add, eval_sub, eval_mul, eval_C, eval_mul, eval_C]
    have hB_det_exp : B.det =
        B 0 0 * B 1 1 * B 2 2 - B 0 0 * B 1 2 * B 2 1 -
        B 0 1 * B 1 0 * B 2 2 + B 0 1 * B 1 2 * B 2 0 +
        B 0 2 * B 1 0 * B 2 1 - B 0 2 * B 1 1 * B 2 0 := by
      rw [Matrix.det_fin_three]
    have hm'_det_exp :
        m' 0 0 * m' 1 1 * m' 2 2 - m' 0 0 * m' 1 2 * m' 2 1 -
        m' 0 1 * m' 1 0 * m' 2 2 + m' 0 1 * m' 1 2 * m' 2 0 +
        m' 0 2 * m' 1 0 * m' 2 1 - m' 0 2 * m' 1 1 * m' 2 0 = 0 := by
      rw [← hm'_det0, Matrix.det_fin_three]; simp only [of_apply]
    have hk0 := eval_zero_pderiv_inl_of_mem_affIdeal hX₁ hB_mem 0
    have hk1 := eval_zero_pderiv_inl_of_mem_affIdeal hX₁ hB_mem 1
    rw [hB_det_exp] at hk0 hk1
    simp only [map_sub, map_add, hp_mul3, hB_zero, hpB] at hk0 hk1
    rw [hd0_vals.1, hd0_vals.2.1, hd0_vals.2.2.1, hd0_vals.2.2.2.1, hd0_vals.2.2.2.2.1,
      hd0_vals.2.2.2.2.2.1, hd0_vals.2.2.2.2.2.2.1, hd0_vals.2.2.2.2.2.2.2.1,
      hd0_vals.2.2.2.2.2.2.2.2] at hk0
    rw [hd1_vals.1, hd1_vals.2.1, hd1_vals.2.2.1, hd1_vals.2.2.2.1, hd1_vals.2.2.2.2.1,
      hd1_vals.2.2.2.2.2.1, hd1_vals.2.2.2.2.2.2.1, hd1_vals.2.2.2.2.2.2.2.1,
      hd1_vals.2.2.2.2.2.2.2.2] at hk1
    have hQ0_mul : eval uw' Δ * (m' 1 0 * m' 2 1 - m' 1 1 * m' 2 0) = 0 := by
      linear_combination 3 * eval 0 (pderiv (Sum.inl 0) Δ) * hm'_det_exp - hk0
    have hQ1_mul : eval uw' Δ * (m' 1 0 * m' 2 2 - m' 1 2 * m' 2 0) = 0 := by
      linear_combination hk1 - 3 * eval 0 (pderiv (Sum.inl 1) Δ) * hm'_det_exp
    have hQ0_0 : m' 1 0 * m' 2 1 - m' 1 1 * m' 2 0 = 0 :=
      (mul_eq_zero.mp hQ0_mul).resolve_left hδ'
    have hQ1_0 : m' 1 0 * m' 2 2 - m' 1 2 * m' 2 0 = 0 :=
      (mul_eq_zero.mp hQ1_mul).resolve_left hδ'
    refine ⟨?_, ?_⟩
    · have hQ0_eq : Q₀ = A 1 0 * A 2 1 - A 1 1 * A 2 0 := rfl
      rw [hQ0_eq, eval_sub, eval_mul, eval_mul]; exact hQ0_0
    · have hQ1_eq : Q₁ = A 1 0 * A 2 2 - A 1 2 * A 2 0 := rfl
      rw [hQ1_eq, eval_sub, eval_mul, eval_mul]; exact hQ1_0
  have hmem_of : ∀ Q : MvPolynomial (Fin 2 ⊕ Fin 3) K,
      (∀ uw' ∈ affChart X₁, eval uw' Δ ≠ 0 → eval uw' Q = 0) → Q ∈ affIdeal K X₁ :=
    fun Q hQ ↦ ((isPrime_affIdeal hX₁).mem_or_mem <|
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw' huw' ↦ by
        rw [aeval_eq_eval, eval_mul]
        by_cases hδ' : eval uw' Δ = 0
        · simp [hδ']
        · rw [hQ uw' huw' hδ', mul_zero]).resolve_left hΔ_not
  exact ⟨hmem_of Q₀ fun uw' huw' hδ' ↦ (hprod_van huw' hδ').1,
    hmem_of Q₁ fun uw' huw' hδ' ↦ (hprod_van huw' hδ').2⟩

/-- **Degeneracy of Second Fundamental Form Rank $1$**: over an algebraically closed field of
characteristic zero, if `sffQuadRank K f = 1`, then `hessDet2 (quadJetW f c₀) = 0` for all $c_0$. -/
theorem hessDet2_eq_zero_of_sffQuadRank_eq_one {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (hrk : sffQuadRank K f = 1) (c₀ : Fin 3) :
    hessDet2 (quadJetW f c₀) = 0 := by
  by_contra hdet
  obtain ⟨X₁, f₁, hX₁, hf₁, hq0, hq1, hq2⟩ := exists_tangNormal_quadJetW_mul hX hf hrk hdet
  clear hX hf hrk hdet X f c₀
  obtain ⟨m₁, h₁, hm₁_ge3, hh₁_ne, hh₁_hom, hjet1⟩ :=
    exists_minDeg_jetW_of_quadJetW_eq_zero hX₁ hf₁ hq1
  have hex_comb : ∀ r : K, ∃ (m₂ : ℕ) (h₂ : MvPolynomial (Fin 2) K),
      3 ≤ m₂ ∧ h₂ ≠ 0 ∧ h₂.IsHomogeneous m₂ ∧
      ∀ N : ℕ, m₂ ≤ N → HasMinDeg (m₂ + 1) ((jetW f₁ N 2 - C r * jetW f₁ N 1) - h₂) := fun r ↦ by
    have hnot_aff : MvPolynomial.X (Sum.inr 2) - C r * MvPolynomial.X (Sum.inr 1) ∉
        affIdeal K X₁ := by
      have hdeg : (MvPolynomial.X (Sum.inr 2) - C r * MvPolynomial.X (Sum.inr 1) :
          MvPolynomial (Fin 2 ⊕ Fin 3) K).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · simp [MvPolynomial.totalDegree_X]
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      exact notMem_affIdeal_of_totalDegree_le_one hX₁ hdeg
        (uw₀ := Pi.single (Sum.inr 2) 1) (by simp)
    rw [mem_affIdeal_iff_forall_jetW hX₁ hf₁] at hnot_aff; push Not at hnot_aff
    simp only [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_X,
      Sum.elim_inr] at hnot_aff
    exact exists_minDeg_of_seq (fun k ↦ jetW f₁ k 2 - C r * jetW f₁ k 1)
      (fun k ↦ hasMinDeg_sub (hasMinDeg_jetW_two hf₁ k 2)
        (hasMinDeg_C_mul r (hasMinDeg_jetW_two hf₁ k 1)))
      (fun k hk ↦ by
        rw [map_sub, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul_of_tower,
          homogeneousComponent_two_jetW hf₁ hk 2, homogeneousComponent_two_jetW hf₁ hk 1,
          hq2, hq1, smul_zero, sub_zero])
      (fun k ↦ by
        rw [show (jetW f₁ (k + 1) 2 - C r * jetW f₁ (k + 1) 1) -
            (jetW f₁ k 2 - C r * jetW f₁ k 1) =
            (jetW f₁ (k + 1) 2 - jetW f₁ k 2) - C r * (jetW f₁ (k + 1) 1 - jetW f₁ k 1) by ring]
        exact hasMinDeg_sub (hasMinDeg_jetW_sub hf₁ k 2)
          (hasMinDeg_C_mul r (hasMinDeg_jetW_sub hf₁ k 1)))
      hnot_aff
  have hex_r_nonprop : ∃ (r : K) (m₂ : ℕ) (h₂ : MvPolynomial (Fin 2) K),
      3 ≤ m₂ ∧ h₂ ≠ 0 ∧ h₂.IsHomogeneous m₂ ∧
      (∀ N : ℕ, m₂ ≤ N → HasMinDeg (m₂ + 1) ((jetW f₁ N 2 - C r * jetW f₁ N 1) - h₂)) ∧
      ¬ (m₁ = m₂ ∧ ∃ c : K, h₂ = C c * h₁) := by
    obtain ⟨m₂₀, h₂₀, hm₂₀_3, hh₂₀_ne, hh₂₀_hom, hjet2₀⟩ := hex_comb 0
    by_cases hprop : m₁ = m₂₀ ∧ ∃ r₀ : K, h₂₀ = C r₀ * h₁
    · obtain ⟨hm_eq, r₀, hr₀⟩ := hprop
      obtain ⟨m₂, h₂, hm₂_3, hh₂_ne, hh₂_hom, hjet2⟩ := hex_comb r₀
      refine ⟨r₀, m₂, h₂, hm₂_3, hh₂_ne, hh₂_hom, hjet2, fun ⟨hm12, _⟩ ↦ ?_⟩
      let M := max m₁ (max m₂₀ m₂)
      have hcomb_min : HasMinDeg (m₁ + 1) (jetW f₁ M 2 - C r₀ * jetW f₁ M 1) := by
        have h1 := hjet1 M (le_max_left _ _)
        have h2 := hjet2₀ M ((le_max_left _ _).trans (le_max_right _ _))
        rw [map_zero, zero_mul, sub_zero, ← hm_eq, hr₀] at h2
        rw [show jetW f₁ M 2 - C r₀ * jetW f₁ M 1 =
            (jetW f₁ M 2 - C r₀ * h₁) - C r₀ * (jetW f₁ M 1 - h₁) by ring]
        exact hasMinDeg_sub h2 (hasMinDeg_C_mul r₀ h1)
      have hdiff_min := hjet2 M ((le_max_right _ _).trans (le_max_right _ _))
      rw [← hm12] at hdiff_min
      have hc1 := (hasMinDeg_iff_homogeneousComponent (m₁ + 1) _).mp hcomb_min m₁ (by omega)
      have hc2 := (hasMinDeg_iff_homogeneousComponent (m₁ + 1) _).mp hdiff_min m₁ (by omega)
      rw [map_sub, hc1, zero_sub, neg_eq_zero,
        MvPolynomial.homogeneousComponent_of_mem (hm12 ▸ hh₂_hom), ite_eq_left rfl] at hc2
      exact hh₂_ne hc2
    · exact ⟨0, m₂₀, h₂₀, hm₂₀_3, hh₂₀_ne, hh₂₀_hom, hjet2₀, hprop⟩
  obtain ⟨r, m₂, h₂, hm₂_ge3, hh₂_ne, hh₂_hom, hjet2, hnonprop⟩ := hex_r_nonprop
  let Δ := (jacW f₁).det
  let Y : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K :=
    ![MvPolynomial.X (Sum.inr 0), MvPolynomial.X (Sum.inr 1),
      MvPolynomial.X (Sum.inr 2) - C r * MvPolynomial.X (Sum.inr 1)]
  let CV : Fin 2 → Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K := fun i ↦
    ![cramerVec f₁ i (Sum.inr 0), cramerVec f₁ i (Sum.inr 1),
      cramerVec f₁ i (Sum.inr 2) - C r * cramerVec f₁ i (Sum.inr 1)]
  let A : Fin 3 → Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K := fun b j ↦
    ![Δ * Y b - MvPolynomial.X (Sum.inl 0) * CV 0 b - MvPolynomial.X (Sum.inl 1) * CV 1 b,
      CV 0 b, CV 1 b] j
  have hΔ_not : Δ ∉ affIdeal K X₁ := fun hm ↦ by
    have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX₁)
    rw [aeval_eq_eval, eval_zero_jacW_det hf₁] at h0; exact one_ne_zero h0
  have htan_rel : ∀ {uw : Fin 2 ⊕ Fin 3 → K}, uw ∈ affChart X₁ →
      eval uw Δ ≠ 0 → ∀ {z : Fin 6 → K},
      z ∈ Projectivization.affineTangentSpace X₁
        (Projectivization.mk K (affLift uw) (affLift_ne_zero uw)) →
      (![z 0, z 1, z 2] = 0 → z = 0) ∧
      ∀ b : Fin 3, z 0 * eval uw (A b 0) + z 1 * eval uw (A b 1) + z 2 * eval uw (A b 2) =
        eval uw Δ * (![z 3, z 4, z 5 - r * z 4] b) := by
    intro uw huw hδ z hz
    rw [affineTangentSpace_affLift_eq hX₁ hf₁ huw hδ (affLift_ne_zero uw)] at hz
    let vtan : Fin 2 → Fin 6 → K := fun i ↦
      ![0, if 0 = i then 1 else 0, if 1 = i then 1 else 0,
        (eval uw Δ)⁻¹ * eval uw (cramerVec f₁ i (Sum.inr 0)),
        (eval uw Δ)⁻¹ * eval uw (cramerVec f₁ i (Sum.inr 1)),
        (eval uw Δ)⁻¹ * eval uw (cramerVec f₁ i (Sum.inr 2))]
    have hsub : Submodule.span K {affLift uw, vtan 0, vtan 1} ≤
        Submodule.span K (Set.range ![affLift uw, vtan 0, vtan 1]) :=
      Submodule.span_mono fun x hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hm_lin := hsub hz
    rw [← Fintype.range_linearCombination] at hm_lin
    obtain ⟨α, hα⟩ := hm_lin
    rw [Fintype.linearCombination_apply, Fin.sum_univ_three] at hα
    have hα0 := congrFun hα 0
    have hα1 := congrFun hα (liftIdx (Sum.inl 0))
    have hα2 := congrFun hα (liftIdx (Sum.inl 1))
    simp only [show ![affLift uw, vtan 0, vtan 1] 2 = vtan 1 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      affLift_zero_coord, affLift_liftIdx] at hα0 hα1 hα2
    have hv0 : vtan 0 0 = 0 ∧ vtan 1 0 = 0 ∧ vtan 0 1 = 1 ∧ vtan 1 1 = 0 ∧
        vtan 0 2 = 0 ∧ vtan 1 2 = 1 := by simp [vtan]
    simp only [liftIdx_inl_zero, liftIdx_inl_one, hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2.1,
      hv0.2.2.2.2.1, hv0.2.2.2.2.2, mul_zero, mul_one, add_zero] at hα0 hα1 hα2
    refine ⟨fun hz012 ↦ ?_, fun b ↦ ?_⟩
    · have hz0 : z 0 = 0 := congrFun hz012 0
      have hz1 : z 1 = 0 := congrFun hz012 1
      have hz2 : z 2 = 0 := congrFun hz012 2
      have ha0 : α 0 = 0 := hα0.trans hz0
      have ha1 : α 1 = 0 := by linear_combination hα1 - uw (Sum.inl 0) * ha0 + hz1
      have ha2 : α 2 = 0 := by linear_combination hα2 - uw (Sum.inl 1) * ha0 + hz2
      rw [← hα]; simp [ha0, ha1, ha2]
    · have hc_eq : ∀ c : Fin 3,
          eval uw Δ * z (liftIdx (Sum.inr c)) =
            z 0 * eval uw Δ * uw (Sum.inr c) +
            (z 1 - z 0 * uw (Sum.inl 0)) * eval uw (cramerVec f₁ 0 (Sum.inr c)) +
            (z 2 - z 0 * uw (Sum.inl 1)) * eval uw (cramerVec f₁ 1 (Sum.inr c)) := fun c ↦ by
        have hc := congrFun hα (liftIdx (Sum.inr c))
        simp only [show ![affLift uw, vtan 0, vtan 1] 2 = vtan 1 from rfl,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          affLift_liftIdx] at hc
        have hv0c : vtan 0 (liftIdx (Sum.inr c)) =
            (eval uw Δ)⁻¹ * eval uw (cramerVec f₁ 0 (Sum.inr c)) := by fin_cases c <;> rfl
        have hv1c : vtan 1 (liftIdx (Sum.inr c)) =
            (eval uw Δ)⁻¹ * eval uw (cramerVec f₁ 1 (Sum.inr c)) := by fin_cases c <;> rfl
        have ha1_eq : α 1 = z 1 - z 0 * uw (Sum.inl 0) := by
          linear_combination hα1 - uw (Sum.inl 0) * hα0
        have ha2_eq : α 2 = z 2 - z 0 * uw (Sum.inl 1) := by
          linear_combination hα2 - uw (Sum.inl 1) * hα0
        have hinv_δ : eval uw Δ * (eval uw Δ)⁻¹ = 1 := mul_inv_cancel₀ hδ
        rw [hv0c, hv1c, hα0, ha1_eq, ha2_eq] at hc
        linear_combination -eval uw Δ * hc +
          ((z 1 - z 0 * uw (Sum.inl 0)) * eval uw (cramerVec f₁ 0 (Sum.inr c)) +
            (z 2 - z 0 * uw (Sum.inl 1)) * eval uw (cramerVec f₁ 1 (Sum.inr c))) * hinv_δ
      have hc0 := hc_eq 0; have hc1 := hc_eq 1; have hc2 := hc_eq 2
      simp only [liftIdx_inr_zero, liftIdx_inr_one, liftIdx_inr_two] at hc0 hc1 hc2
      fin_cases b
      · dsimp only [Fin.zero_eta, A, Y, CV]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          show ∀ x y w : MvPolynomial (Fin 2 ⊕ Fin 3) K, ![x, y, w] 2 = w from fun _ _ _ ↦ rfl,
          map_sub, map_mul, eval_X]
        linear_combination -hc0
      · dsimp only [Fin.mk_one, A, Y, CV]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          show ∀ x y w : MvPolynomial (Fin 2 ⊕ Fin 3) K, ![x, y, w] 2 = w from fun _ _ _ ↦ rfl,
          map_sub, map_mul, eval_X]
        linear_combination -hc1
      · dsimp only [Fin.reduceFinMk, A, Y, CV]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          show ∀ x y w : MvPolynomial (Fin 2 ⊕ Fin 3) K, ![x, y, w] 2 = w from fun _ _ _ ↦ rfl,
          show ∀ x y w : K, ![x, y, w] 2 = w from fun _ _ _ ↦ rfl,
          map_sub, map_mul, eval_C, eval_X]
        linear_combination -hc2 + r * hc1
  let Q₀ : MvPolynomial (Fin 2 ⊕ Fin 3) K := A 1 0 * A 2 1 - A 1 1 * A 2 0
  let Q₁ : MvPolynomial (Fin 2 ⊕ Fin 3) K := A 1 0 * A 2 2 - A 1 2 * A 2 0
  have hY0 : ∀ b : Fin 3, eval 0 (Y b) = 0 := fun b ↦ by
    fin_cases b
    · exact eval_X _
    · exact eval_X _
    · change eval 0 (MvPolynomial.X (Sum.inr 2) - C r * MvPolynomial.X (Sum.inr 1)) = 0
      rw [eval_sub, eval_mul, eval_C, eval_X, eval_X]; simp
  have hpY0 : ∀ (k : Fin 2) (b : Fin 3), eval 0 (pderiv (Sum.inl k) (Y b)) = 0 :=
    fun k b ↦ by fin_cases b <;> simp [Y, pderiv_X]
  have hCV0 : ∀ (i : Fin 2) (b : Fin 3), eval 0 (CV i b) = 0 := fun i b ↦ by
    fin_cases b
    · exact eval_zero_cramerVec_inr hf₁ i 0
    · exact eval_zero_cramerVec_inr hf₁ i 1
    · change eval 0 (cramerVec f₁ i (Sum.inr 2) - C r * cramerVec f₁ i (Sum.inr 1)) = 0
      rw [eval_sub, eval_mul, eval_C, eval_zero_cramerVec_inr hf₁,
        eval_zero_cramerVec_inr hf₁, mul_zero, sub_zero]
  have hdCV_12 : ∀ (k i : Fin 2),
      eval 0 (pderiv (Sum.inl k) (CV i 1)) = 0 ∧
      eval 0 (pderiv (Sum.inl k) (CV i 2)) = 0 := fun k i ↦ by
    refine ⟨?_, ?_⟩
    · change eval 0 (pderiv (Sum.inl k) (cramerVec f₁ i (Sum.inr 1))) = 0
      rw [eval_zero_pderiv_inl_cramerVec_eq_quadJetW hf₁ k i 1, hq1]; simp
    · change eval 0 (pderiv (Sum.inl k)
        (cramerVec f₁ i (Sum.inr 2) - C r * cramerVec f₁ i (Sum.inr 1))) = 0
      rw [(pderiv (Sum.inl k)).map_sub, pderiv_mul, pderiv_C, zero_mul, zero_add, eval_sub,
        eval_mul, eval_C, eval_zero_pderiv_inl_cramerVec_eq_quadJetW hf₁ k i 2,
        eval_zero_pderiv_inl_cramerVec_eq_quadJetW hf₁ k i 1, hq2, hq1]
      simp
  have hdCV_0 : ∀ k i : Fin 2,
      eval 0 (pderiv (Sum.inl k) (CV i 0)) = if k = i then 0 else 1 := fun k i ↦ by
    change eval 0 (pderiv (Sum.inl k) (cramerVec f₁ i (Sum.inr 0))) = _
    rw [eval_zero_pderiv_inl_cramerVec_eq_quadJetW hf₁ k i 0, hq0]
    fin_cases k <;> fin_cases i <;> simp [pderiv_X]
  have hQ_mem : Q₀ ∈ affIdeal K X₁ ∧ Q₁ ∈ affIdeal K X₁ :=
    tangent_minors_mem_affIdeal hX₁ r Δ Y CV hΔ_not (eval_zero_jacW_det hf₁) hY0 hpY0 hCV0
      hdCV_12 hdCV_0 htan_rel
  -- Substitute jetW f₁ (m₁ + m₂) into Q₀ and Q₁
  let N := m₁ + m₂
  let φN : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (Sum.elim MvPolynomial.X (jetW f₁ N))
  let Δ_N := φN Δ
  let W₁ := jetW f₁ N 1
  let W₂ := jetW f₁ N 2 - C r * jetW f₁ N 1
  let U₁ := W₁ - MvPolynomial.X 0 * pderiv 0 W₁ - MvPolynomial.X 1 * pderiv 1 W₁
  let U₂ := W₂ - MvPolynomial.X 0 * pderiv 0 W₂ - MvPolynomial.X 1 * pderiv 1 W₂
  have hW₁_rem : HasMinDeg (m₁ + 1) (W₁ - h₁) := hjet1 N (by dsimp only [N]; omega)
  have hW₂_rem : HasMinDeg (m₂ + 1) (W₂ - h₂) := hjet2 N (by dsimp only [N]; omega)
  have hW₁_min : HasMinDeg m₁ W₁ := by
    rw [show W₁ = h₁ + (W₁ - h₁) by abel]
    exact hasMinDeg_add (isHomogeneous_hasMinDeg hh₁_hom) (hasMinDeg_mono (by omega) hW₁_rem)
  have hW₂_min : HasMinDeg m₂ W₂ := by
    rw [show W₂ = h₂ + (W₂ - h₂) by abel]
    exact hasMinDeg_add (isHomogeneous_hasMinDeg hh₂_hom) (hasMinDeg_mono (by omega) hW₂_rem)
  have hX_min1 : ∀ j : Fin 2, HasMinDeg 1 (MvPolynomial.X j : MvPolynomial (Fin 2) K) :=
    fun j ↦ (hasMinDeg_one_iff_eval_zero _).mpr (by simp)
  have hU_min : ∀ {m : ℕ} {P : MvPolynomial (Fin 2) K}, 1 ≤ m → HasMinDeg m P →
      HasMinDeg m (P - MvPolynomial.X 0 * pderiv 0 P - MvPolynomial.X 1 * pderiv 1 P) :=
    fun {m P} hm hP ↦ hasMinDeg_sub (hasMinDeg_sub hP
      (hasMinDeg_mono (by omega) (hasMinDeg_mul (hX_min1 0) (hasMinDeg_pderiv 0 hP))))
      (hasMinDeg_mono (by omega) (hasMinDeg_mul (hX_min1 1) (hasMinDeg_pderiv 1 hP)))
  have hU₁_min : HasMinDeg m₁ U₁ := hU_min (by omega) hW₁_min
  have hU₂_min : HasMinDeg m₂ U₂ := hU_min (by omega) hW₂_min
  have hΔ2_0 : eval 0 (Δ_N ^ 2) ≠ 0 := by
    have hc := AlgHom.congr_fun
      (comp_aeval (Sum.elim MvPolynomial.X (jetW f₁ N)) (aeval (0 : Fin 2 → K))) Δ
    simp only [AlgHom.comp_apply, aeval_eq_eval] at hc
    have hz : (fun k : Fin 2 ⊕ Fin 3 ↦ eval (0 : Fin 2 → K)
        (Sum.elim MvPolynomial.X (jetW f₁ N) k)) = 0 := by
      ext (_ | c)
      · simp
      · exact (hasMinDeg_one_iff_eval_zero _).mp
          (hasMinDeg_mono (by decide) (hasMinDeg_jetW_two hf₁ N c))
    rw [hz] at hc
    rw [map_pow, show eval 0 Δ_N = eval 0 Δ from hc, eval_zero_jacW_det hf₁, one_pow]
    exact one_ne_zero
  have hlead_eq : ∀ i : Fin 2,
      (1 - C (m₁ : K)) * h₁ * pderiv i h₂ - pderiv i h₁ * ((1 - C (m₂ : K)) * h₂) = 0 := by
    intro i
    let Qi : MvPolynomial (Fin 2 ⊕ Fin 3) K := if i = 0 then Q₀ else Q₁
    have hQi_mem : Qi ∈ affIdeal K X₁ := by fin_cases i <;> [exact hQ_mem.1; exact hQ_mem.2]
    have hQi_jet : HasMinDeg (N + 2) (φN Qi) :=
      (mem_affIdeal_iff_forall_jetW hX₁ hf₁ Qi).mp hQi_mem N
    let E₁ : Fin 2 → MvPolynomial (Fin 2) K := fun j ↦
      Δ_N * pderiv j W₁ - φN (CV j 1)
    let E₂ : Fin 2 → MvPolynomial (Fin 2) K := fun j ↦
      Δ_N * pderiv j W₂ - φN (CV j 2)
    have hE₁ : ∀ j : Fin 2, HasMinDeg (N + 1) (E₁ j) := fun j ↦ hasMinDeg_cramerVec_jetW hf₁ N j 1
    have hE₂ : ∀ j : Fin 2, HasMinDeg (N + 1) (E₂ j) := fun j ↦ by
      have heq : E₂ j = (Δ_N * pderiv j (jetW f₁ N 2) - φN (cramerVec f₁ j (Sum.inr 2))) -
          C r * E₁ j := by
        have hCV2 : CV j 2 = cramerVec f₁ j (Sum.inr 2) - C r * cramerVec f₁ j (Sum.inr 1) := rfl
        have hCV1 : CV j 1 = cramerVec f₁ j (Sum.inr 1) := rfl
        dsimp only [E₂, E₁, W₂]
        rw [hCV2, hCV1, (pderiv j).map_sub, pderiv_mul, pderiv_C, zero_mul, zero_add,
          map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        ring
      rw [heq]
      exact hasMinDeg_sub (hasMinDeg_cramerVec_jetW hf₁ N j 2) (hasMinDeg_C_mul r (hE₁ j))
    let R₁₀ := MvPolynomial.X 0 * E₁ 0 + MvPolynomial.X 1 * E₁ 1
    let R₂₀ := MvPolynomial.X 0 * E₂ 0 + MvPolynomial.X 1 * E₂ 1
    have hR₁₀ : HasMinDeg (N + 2) R₁₀ := hasMinDeg_add
      (hasMinDeg_mono (by omega) (hasMinDeg_mul (hX_min1 0) (hE₁ 0)))
      (hasMinDeg_mono (by omega) (hasMinDeg_mul (hX_min1 1) (hE₁ 1)))
    have hR₂₀ : HasMinDeg (N + 2) R₂₀ := hasMinDeg_add
      (hasMinDeg_mono (by omega) (hasMinDeg_mul (hX_min1 0) (hE₂ 0)))
      (hasMinDeg_mono (by omega) (hasMinDeg_mul (hX_min1 1) (hE₂ 1)))
    have hA10 : φN (A 1 0) = Δ_N * U₁ + R₁₀ := by
      have hA10_eq : A 1 0 = Δ * MvPolynomial.X (Sum.inr 1) -
          MvPolynomial.X (Sum.inl 0) * CV 0 1 - MvPolynomial.X (Sum.inl 1) * CV 1 1 := rfl
      rw [hA10_eq]; dsimp only [U₁, R₁₀, E₁]
      simp only [map_sub, map_mul, φN, Δ_N, W₁, aeval_X, Sum.elim_inl, Sum.elim_inr]
      ring
    have hA20 : φN (A 2 0) = Δ_N * U₂ + R₂₀ := by
      have hA20_eq : A 2 0 = Δ * (MvPolynomial.X (Sum.inr 2) - C r * MvPolynomial.X (Sum.inr 1)) -
          MvPolynomial.X (Sum.inl 0) * CV 0 2 - MvPolynomial.X (Sum.inl 1) * CV 1 2 := rfl
      rw [hA20_eq]; dsimp only [U₂, R₂₀, E₂]
      simp only [map_sub, map_mul, φN, Δ_N, W₂, aeval_C, MvPolynomial.algebraMap_eq, aeval_X,
        Sum.elim_inl, Sum.elim_inr]
      ring
    have hQi_id : φN Qi - Δ_N ^ 2 * (U₁ * pderiv i W₂ - pderiv i W₁ * U₂) =
        R₁₀ * (Δ_N * pderiv i W₂ - E₂ i) - Δ_N * U₁ * E₂ i +
        E₁ i * (Δ_N * U₂ + R₂₀) - Δ_N * pderiv i W₁ * R₂₀ := by
      have hAi : φN Qi = φN (A 1 0) * (Δ_N * pderiv i W₂ - E₂ i) -
          (Δ_N * pderiv i W₁ - E₁ i) * φN (A 2 0) := by
        fin_cases i
        · dsimp
          have hQi0 : Qi = A 1 0 * A 2 1 - A 1 1 * A 2 0 := rfl
          have hE20 : E₂ 0 = Δ_N * pderiv 0 W₂ - φN (A 2 1) := rfl
          have hE10 : E₁ 0 = Δ_N * pderiv 0 W₁ - φN (A 1 1) := rfl
          rw [hQi0, hE20, hE10, map_sub, map_mul, map_mul]; ring
        · dsimp
          have hQi1 : Qi = A 1 0 * A 2 2 - A 1 2 * A 2 0 := rfl
          have hE21 : E₂ 1 = Δ_N * pderiv 1 W₂ - φN (A 2 2) := rfl
          have hE11 : E₁ 1 = Δ_N * pderiv 1 W₁ - φN (A 1 2) := rfl
          rw [hQi1, hE21, hE11, map_sub, map_mul, map_mul]; ring
      rw [hAi, hA10, hA20]; ring
    have hdiff_Qi : HasMinDeg N (φN Qi - Δ_N ^ 2 * (U₁ * pderiv i W₂ - pderiv i W₁ * U₂)) := by
      rw [hQi_id]
      have hdW₁ := hasMinDeg_pderiv i hW₁_min
      have h1 : HasMinDeg N (R₁₀ * (Δ_N * pderiv i W₂ - E₂ i)) :=
        hasMinDeg_mono (by dsimp only [N]; omega) (hasMinDeg_mul hR₁₀ (hasMinDeg_zero_left _))
      have h2 : HasMinDeg N (Δ_N * U₁ * E₂ i) :=
        hasMinDeg_mono (by dsimp only [N]; omega)
          (hasMinDeg_mul (hasMinDeg_mul (hasMinDeg_zero_left Δ_N) hU₁_min) (hE₂ i))
      have h3 : HasMinDeg N (E₁ i * (Δ_N * U₂ + R₂₀)) :=
        hasMinDeg_mono (by dsimp only [N]; omega) (hasMinDeg_mul (hE₁ i) (hasMinDeg_zero_left _))
      have h4 : HasMinDeg N (Δ_N * pderiv i W₁ * R₂₀) :=
        hasMinDeg_mono (by dsimp only [N]; omega)
          (hasMinDeg_mul (hasMinDeg_mul (hasMinDeg_zero_left Δ_N) hdW₁) hR₂₀)
      exact hasMinDeg_sub (hasMinDeg_add (hasMinDeg_sub h1 h2) h3) h4
    have hUW_min : HasMinDeg N (U₁ * pderiv i W₂ - pderiv i W₁ * U₂) := by
      refine hasMinDeg_of_eval_zero_ne_zero_mul hΔ2_0 ?_
      rw [show Δ_N ^ 2 * (U₁ * pderiv i W₂ - pderiv i W₁ * U₂) =
          φN Qi - (φN Qi - Δ_N ^ 2 * (U₁ * pderiv i W₂ - pderiv i W₁ * U₂)) by abel]
      exact hasMinDeg_sub (hasMinDeg_mono (by omega) hQi_jet) hdiff_Qi
    let H₁ := h₁ - MvPolynomial.X 0 * pderiv 0 h₁ - MvPolynomial.X 1 * pderiv 1 h₁
    let H₂ := h₂ - MvPolynomial.X 0 * pderiv 0 h₂ - MvPolynomial.X 1 * pderiv 1 h₂
    have hH₁_eq : H₁ = (1 - C (m₁ : K)) * h₁ := by
      dsimp only [H₁]; linear_combination -(euler_homogeneous_two hh₁_hom)
    have hH₂_eq : H₂ = (1 - C (m₂ : K)) * h₂ := by
      dsimp only [H₂]; linear_combination -(euler_homogeneous_two hh₂_hom)
    have hUH₁ : HasMinDeg (m₁ + 1) (U₁ - H₁) := by
      rw [show U₁ - H₁ = (W₁ - h₁) - MvPolynomial.X 0 * pderiv 0 (W₁ - h₁) -
          MvPolynomial.X 1 * pderiv 1 (W₁ - h₁) by
        dsimp only [U₁, H₁]; simp only [map_sub]; ring]
      exact hU_min (by omega) hW₁_rem
    have hUH₂ : HasMinDeg (m₂ + 1) (U₂ - H₂) := by
      rw [show U₂ - H₂ = (W₂ - h₂) - MvPolynomial.X 0 * pderiv 0 (W₂ - h₂) -
          MvPolynomial.X 1 * pderiv 1 (W₂ - h₂) by
        dsimp only [U₂, H₂]; simp only [map_sub]; ring]
      exact hU_min (by omega) hW₂_rem
    have hH_min : HasMinDeg N (H₁ * pderiv i h₂ - pderiv i h₁ * H₂) := by
      have hid : (U₁ * pderiv i W₂ - pderiv i W₁ * U₂) - (H₁ * pderiv i h₂ - pderiv i h₁ * H₂) =
          (U₁ - H₁) * pderiv i W₂ + H₁ * pderiv i (W₂ - h₂) -
          pderiv i (W₁ - h₁) * U₂ - pderiv i h₁ * (U₂ - H₂) := by
        simp only [map_sub]; ring
      have hd_rem1 := hasMinDeg_pderiv i hW₁_rem
      have hd_rem2 := hasMinDeg_pderiv i hW₂_rem
      have hH₁_min : HasMinDeg m₁ H₁ := by
        rw [hH₁_eq, ← zero_add m₁]
        exact hasMinDeg_mul (hasMinDeg_zero_left _) (isHomogeneous_hasMinDeg hh₁_hom)
      have hdh₁_min := hasMinDeg_pderiv i (isHomogeneous_hasMinDeg hh₁_hom)
      have ht1 : HasMinDeg N ((U₁ - H₁) * pderiv i W₂) :=
        hasMinDeg_mono (by dsimp only [N]; omega) (hasMinDeg_mul hUH₁ (hasMinDeg_pderiv i hW₂_min))
      have ht2 : HasMinDeg N (H₁ * pderiv i (W₂ - h₂)) :=
        hasMinDeg_mono (by dsimp only [N]; omega) (hasMinDeg_mul hH₁_min hd_rem2)
      have ht3 : HasMinDeg N (pderiv i (W₁ - h₁) * U₂) :=
        hasMinDeg_mono (by dsimp only [N]; omega) (hasMinDeg_mul hd_rem1 hU₂_min)
      have ht4 : HasMinDeg N (pderiv i h₁ * (U₂ - H₂)) :=
        hasMinDeg_mono (by dsimp only [N]; omega) (hasMinDeg_mul hdh₁_min hUH₂)
      have hdiff_H : HasMinDeg N
          ((U₁ * pderiv i W₂ - pderiv i W₁ * U₂) - (H₁ * pderiv i h₂ - pderiv i h₁ * H₂)) := by
        rw [hid]; exact hasMinDeg_sub (hasMinDeg_sub (hasMinDeg_add ht1 ht2) ht3) ht4
      rw [show H₁ * pderiv i h₂ - pderiv i h₁ * H₂ =
          (U₁ * pderiv i W₂ - pderiv i W₁ * U₂) -
            ((U₁ * pderiv i W₂ - pderiv i W₁ * U₂) - (H₁ * pderiv i h₂ - pderiv i h₁ * H₂)) by abel]
      exact hasMinDeg_sub hUW_min hdiff_H
    rw [hH₁_eq, hH₂_eq] at hH_min
    have hhom_L : ((1 - C (m₁ : K)) * h₁ * pderiv i h₂ -
        pderiv i h₁ * ((1 - C (m₂ : K)) * h₂)).IsHomogeneous (N - 1) := by
      have hc1 : ((1 - C (m₁ : K)) * h₁).IsHomogeneous m₁ := by
        rw [sub_mul, one_mul]; exact hh₁_hom.sub (hh₁_hom.C_mul _)
      have hc2 : ((1 - C (m₂ : K)) * h₂).IsHomogeneous m₂ := by
        rw [sub_mul, one_mul]; exact hh₂_hom.sub (hh₂_hom.C_mul _)
      have hp1 := isHomogeneous_pderiv_of_pos (by omega) i hh₁_hom
      have hp2 := isHomogeneous_pderiv_of_pos (by omega) i hh₂_hom
      have hl1 : ((1 - C (m₁ : K)) * h₁ * pderiv i h₂).IsHomogeneous (N - 1) := by
        simpa [show m₁ + (m₂ - 1) = N - 1 by dsimp only [N]; omega] using hc1.mul hp2
      have hl2 : (pderiv i h₁ * ((1 - C (m₂ : K)) * h₂)).IsHomogeneous (N - 1) := by
        simpa [show (m₁ - 1) + m₂ = N - 1 by dsimp only [N]; omega] using hp1.mul hc2
      exact hl1.sub hl2
    have h0 := (hasMinDeg_iff_homogeneousComponent N _).mp hH_min (N - 1)
      (by dsimp only [N]; omega)
    rwa [MvPolynomial.homogeneousComponent_of_mem hhom_L, ite_eq_left rfl] at h0
  have he1 := euler_homogeneous_two hh₁_hom
  have he2 := euler_homogeneous_two hh₂_hom
  have hm_eq : m₁ = m₂ := by
    have hcomb : C ((m₂ : K) - (m₁ : K)) * h₁ * h₂ = 0 := by
      rw [map_sub]
      linear_combination MvPolynomial.X 0 * (hlead_eq 0) + MvPolynomial.X 1 * (hlead_eq 1) -
        (1 - C (m₁ : K)) * h₁ * he2 + (1 - C (m₂ : K)) * h₂ * he1
    have hc0 : C ((m₂ : K) - (m₁ : K)) = (0 : MvPolynomial (Fin 2) K) :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hh₂_ne)).resolve_right hh₁_ne
    have hsub0 : (m₂ : K) - (m₁ : K) = 0 := by
      simpa using congrArg (eval (0 : Fin 2 → K)) hc0
    exact (Nat.cast_injective (sub_eq_zero.mp hsub0)).symm
  subst hm_eq
  have hwron : h₁ * pderiv 0 h₂ = h₂ * pderiv 0 h₁ := by
    have h0 := hlead_eq 0
    have hfac : (1 - C (m₁ : K)) * (h₁ * pderiv 0 h₂ - h₂ * pderiv 0 h₁) = 0 := by
      linear_combination h0
    have h1m_ne : (1 - C (m₁ : K) : MvPolynomial (Fin 2) K) ≠ 0 := fun hc ↦ by
      have h1m : ((1 : ℕ) : K) = (m₁ : K) := by
        have hsub : (1 : K) - m₁ = 0 := by simpa using congrArg (eval (0 : Fin 2 → K)) hc
        simpa using sub_eq_zero.mp hsub
      have : 1 = m₁ := Nat.cast_injective h1m
      omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h1m_ne)
  exact hnonprop ⟨rfl, eq_C_mul_of_homog_wronskian_zero hh₁_hom hh₂_hom hh₁_ne hwron⟩

end PointwiseExclusions

end PaperLib.AlgebraicGeometry.ProjectiveSpace
