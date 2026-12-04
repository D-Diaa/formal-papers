module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import PaperLib.Analysis.Spectral.PeriodicSchrodinger
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Delyon–Souillard Absence of Point Spectrum for Random Discrete Schrödinger Operators

Finite-box unique continuation, collar trace bounds for positive contractions and orthogonal
projections, the Pastur–Delyon–Souillard stationary atom-vanishing theorem on
$\ell^2(\mathbb{Z}^d; \mathbb{C})$ without boundedness assumptions on $V$, specializations to
unbounded self-adjoint operators (`LinearPMap.realSpectralPVM`) and bounded `discreteSchrodinger`
operators (`ContinuousLinearMap.realSpectralPVM`), and a deterministic witness proving that
`discreteLaplacian d` ($d \ge 1$) and `JacobiOperator.discreteSchrodinger 0` have no eigenvalues,
using only the standard Lean axioms.
-/

public section
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Topology
namespace PeriodicSchrodinger

/-! ### 1. Inner Box, Boundary Collar, and Cardinality Bounds -/

/-- The discrete inner box $[1, L]^d \subset \mathbb{Z}^d$. -/
def innerBoxFinset (d L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (L : ℤ)

/-- Definitional characterization of `innerBoxFinset`. -/
theorem innerBoxFinset_def (d L : ℕ) :
    innerBoxFinset d L = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (L : ℤ) := by rfl

/-- Membership characterization for `innerBoxFinset d L`. -/
@[simp, grind =] theorem mem_innerBoxFinset_iff (d L : ℕ) (x : Fin d → ℤ) :
    x ∈ innerBoxFinset d L ↔ ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (L : ℤ) := by simp [innerBoxFinset_def]

/-- Exact cardinality $|[1, L]^d| = L^d$ of the inner box. -/
theorem card_innerBoxFinset (d L : ℕ) : (innerBoxFinset d L).card = L ^ d := by
  rw [innerBoxFinset_def, Fintype.card_piFinset]; simp [Int.card_Icc]

/-- The discrete boundary collar of $[1, L]^d$ tailored for forward induction in coordinate $0$. -/
def collarBoxFinset (d L : ℕ) : Finset (Fin d → ℤ) :=
  if hd : 0 < d then if _hL : 0 < L then let i₀ : Fin d := ⟨0, hd⟩
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) ((L : ℤ) + 1)).filter fun x ↦
      (x i₀ ∈ ({0, 1} : Finset ℤ) ∧ ∀ i ≠ i₀, 1 ≤ x i ∧ x i ≤ (L : ℤ)) ∨
      (1 ≤ x i₀ ∧ x i₀ ≤ (L : ℤ) - 1 ∧ ∃ i ≠ i₀, (x i = 0 ∨ x i = (L : ℤ) + 1) ∧
        ∀ j, j ≠ i₀ → j ≠ i → 1 ≤ x j ∧ x j ≤ (L : ℤ))
  else ∅ else ∅

/-- Definitional formula for `collarBoxFinset`. -/
theorem collarBoxFinset_def (d L : ℕ) : collarBoxFinset d L =
    if hd : 0 < d then if _hL : 0 < L then let i₀ : Fin d := ⟨0, hd⟩
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) ((L : ℤ) + 1)).filter fun x ↦
        (x i₀ ∈ ({0, 1} : Finset ℤ) ∧ ∀ i ≠ i₀, 1 ≤ x i ∧ x i ≤ (L : ℤ)) ∨
        (1 ≤ x i₀ ∧ x i₀ ≤ (L : ℤ) - 1 ∧ ∃ i ≠ i₀, (x i = 0 ∨ x i = (L : ℤ) + 1) ∧
          ∀ j, j ≠ i₀ → j ≠ i → 1 ≤ x j ∧ x j ≤ (L : ℤ))
    else ∅ else ∅ := by rfl

/-- Membership characterization for `collarBoxFinset d L` when `1 ≤ d` and `1 ≤ L`. -/
theorem mem_collarBoxFinset_iff {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (x : Fin d → ℤ) :
    x ∈ collarBoxFinset d L ↔
      (x ⟨0, hd⟩ ∈ ({0, 1} : Finset ℤ) ∧ ∀ i ≠ ⟨0, hd⟩, 1 ≤ x i ∧ x i ≤ (L : ℤ)) ∨
      (1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (L : ℤ) - 1 ∧ ∃ i ≠ ⟨0, hd⟩,
        (x i = 0 ∨ x i = (L : ℤ) + 1) ∧ ∀ j, j ≠ ⟨0, hd⟩ → j ≠ i → 1 ≤ x j ∧ x j ≤ (L : ℤ)) := by
  rw [collarBoxFinset_def]; split_ifs with hd0 hL0 <;> try omega
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_, h⟩⟩
  rcases h with ⟨h0, hrest⟩ | ⟨h0l, h0u, i, hi0, hi, hrest⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h0
    rcases eq_or_ne j ⟨0, hd0⟩ with rfl | hj <;> [omega; (have := hrest j hj; omega)]
  · rcases eq_or_ne j ⟨0, hd0⟩ with rfl | hj0 <;> [omega;
      rcases eq_or_ne j i with rfl | hji <;> [omega; (have := hrest j hj0 hji; omega)]]

private lemma card_piFinset_pair_slice {d L : ℕ} (i : Fin d) (s : Finset ℤ) (hs : s.card = 2) :
    (Fintype.piFinset fun j : Fin d ↦
      if j = i then s else Finset.Icc (1 : ℤ) (L : ℤ)).card = 2 * L ^ (d - 1) := by
  have hc : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hs, Finset.prod_congr rfl fun j hj ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hj h).elim, hc],
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- Cardinality bound $|\partial^+ \Lambda_L| \le 2 d L^{d - 1}$ for `1 ≤ d` and `1 ≤ L`. -/
theorem card_collarBoxFinset_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (collarBoxFinset d L).card ≤ 2 * d * L ^ (d - 1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let frontBox : Finset (Fin d → ℤ) := Fintype.piFinset fun j : Fin d ↦
    if j = i₀ then ({0, 1} : Finset ℤ) else Finset.Icc (1 : ℤ) (L : ℤ)
  let sideBox (i : Fin d) : Finset (Fin d → ℤ) := Fintype.piFinset fun j : Fin d ↦
    if j = i then ({0, (L : ℤ) + 1} : Finset ℤ) else Finset.Icc (1 : ℤ) (L : ℤ)
  have hsub : collarBoxFinset d L ⊆ frontBox ∪ (Finset.univ.erase i₀).biUnion sideBox := by
    intro x hx; rw [mem_collarBoxFinset_iff hd hL] at hx
    rcases hx with ⟨h0, hrest⟩ | ⟨h0l, h0u, i, hi0, hi, hrest⟩
    · refine Finset.mem_union_left _ (Fintype.mem_piFinset.mpr fun j ↦ ?_)
      split_ifs with hj <;> [simpa [i₀, hj] using h0; exact Finset.mem_Icc.mpr (hrest j hj)]
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hi0,
        Finset.mem_univ i⟩, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩)
      split_ifs with hji
      · subst hji; rcases hi with hi' | hi' <;> simp [hi']
      · rw [Finset.mem_Icc]; rcases eq_or_ne j i₀ with rfl | hj0
        · dsimp only [i₀] at *; omega
        · exact hrest j hj0 hji
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left Finset.card_biUnion_le _).trans_eq ?_))
  rw [card_piFinset_pair_slice i₀ {0, 1} (by simp), Finset.sum_congr rfl fun i _ ↦
    card_piFinset_pair_slice i {0, (L : ℤ) + 1} (Finset.card_pair (by omega)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, smul_eq_mul]
  rcases d with _ | d <;> [omega; (simp only [Nat.add_sub_cancel]; ring)]

/-! ### 2. Finite-Box Unique Continuation -/

/-- **Finite-box unique continuation**: for arbitrary real potentials $V : \mathbb{Z}^d \to
\mathbb{R}$ and $E \in \mathbb{R}$, any solution of $(\Delta + V) u = E u$ on $\mathbb{Z}^d$ that
vanishes on `collarBoxFinset d L` vanishes on `innerBoxFinset d L`. -/
theorem discreteSchrodinger_box_unique_continuation {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (V : (Fin d → ℤ) → ℝ) (E : ℝ) (u : (Fin d → ℤ) → ℂ)
    (heq : ∀ x : Fin d → ℤ, (∑ j : Fin d, (u (x + coordUnit d j) + u (x - coordUnit d j))) +
      (V x : ℂ) * u x = (E : ℂ) * u x)
    (hcollar : ∀ x ∈ collarBoxFinset d L, u x = 0) : ∀ x ∈ innerBoxFinset d L, u x = 0 := by
  have hslice : ∀ k : ℕ, 1 ≤ k → k ≤ L → ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = (k : ℤ) →
      (∀ i ≠ ⟨0, hd⟩, 1 ≤ x i ∧ x i ≤ (L : ℤ)) → u x = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkL x hx0 hrest
      by_cases hk1' : k = 1
      · exact hcollar x ((mem_collarBoxFinset_iff hd hL x).mpr
          (Or.inl ⟨by rw [hx0, hk1']; simp, hrest⟩))
      · let z : Fin d → ℤ := x - coordUnit d ⟨0, hd⟩
        have hz0 : z ⟨0, hd⟩ = ((k - 1 : ℕ) : ℤ) := by
          simp only [z, Pi.sub_apply, coordUnit_apply, ↓reduceIte, hx0]; omega
        have huz : u z = 0 := ih (k - 1) (by omega) (by omega) (by omega) z hz0 fun i hi ↦ by
          simpa [z, coordUnit_apply, hi] using hrest i hi
        have hu_back : u (z - coordUnit d ⟨0, hd⟩) = 0 := by
          by_cases hk2' : k = 2
          · exact hcollar _ ((mem_collarBoxFinset_iff hd hL _).mpr (Or.inl
              ⟨by simp [coordUnit_apply, hz0, hk2'], fun i hi ↦ by
                simpa [z, coordUnit_apply, hi] using hrest i hi⟩))
          · exact ih (k - 2) (by omega) (by omega) (by omega) (z - coordUnit d ⟨0, hd⟩)
              (by simp only [Pi.sub_apply, coordUnit_apply, ↓reduceIte, hz0]; omega) fun i hi ↦ by
                simpa [z, coordUnit_apply, hi] using hrest i hi
        have hside_pt (j : Fin d) (hj0 : j ≠ ⟨0, hd⟩) (y : Fin d → ℤ)
            (hy0 : y ⟨0, hd⟩ = ((k - 1 : ℕ) : ℤ)) (hyj : 0 ≤ y j ∧ y j ≤ (L : ℤ) + 1)
            (hyrest : ∀ m ≠ ⟨0, hd⟩, m ≠ j → 1 ≤ y m ∧ y m ≤ (L : ℤ)) : u y = 0 := by
          by_cases hyb : y j = 0 ∨ y j = (L : ℤ) + 1
          · exact hcollar y ((mem_collarBoxFinset_iff hd hL y).mpr
              (Or.inr ⟨by omega, by omega, j, hj0, hyb, hyrest⟩))
          · refine ih (k - 1) (by omega) (by omega) (by omega) y hy0 fun m hm0 ↦ ?_
            rcases eq_or_ne m j with rfl | hmj <;> [omega; exact hyrest m hm0 hmj]
        have hu_side (j : Fin d) (hj0 : j ≠ ⟨0, hd⟩) :
            u (z + coordUnit d j) + u (z - coordUnit d j) = 0 := by
          have hxj := hrest j hj0
          have hr : ∀ m ≠ ⟨0, hd⟩, m ≠ j → 1 ≤ z m ∧ z m ≤ (L : ℤ) := fun m hm0 _ ↦ by
            simpa [z, coordUnit_apply, hm0] using hrest m hm0
          rw [hside_pt j hj0 (z + coordUnit d j) (by simp [coordUnit_apply, hj0.symm, hz0])
              (by simp [z, coordUnit_apply, hj0]; omega) (fun m hm0 hmj ↦ by
                simpa [z, coordUnit_apply, hmj] using hr m hm0 hmj),
            hside_pt j hj0 (z - coordUnit d j) (by simp [coordUnit_apply, hj0.symm, hz0])
              (by simp [z, coordUnit_apply, hj0]; omega) (fun m hm0 hmj ↦ by
                simpa [z, coordUnit_apply, hmj] using hr m hm0 hmj), add_zero]
        have heq_z := heq z
        rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hd⟩),
          Finset.sum_eq_zero fun j hj ↦ hu_side j (Finset.ne_of_mem_erase hj), add_zero,
          show z + coordUnit d ⟨0, hd⟩ = x from sub_add_cancel x _, hu_back, add_zero, huz,
          mul_zero, mul_zero, add_zero] at heq_z
  intro x hx; rw [mem_innerBoxFinset_iff] at hx
  have hx0 := hx ⟨0, hd⟩; lift x ⟨0, hd⟩ to ℕ using (by omega) with k hk
  exact hslice k (by omega) (by omega) x hk.symm fun i _ ↦ hx i

/-! ### 3. Box Trace Bound for Positive Contractions and Projections -/

private def boxEmbedding {d : ℕ} (B : Finset (Fin d → ℤ)) :
    EuclideanSpace ℂ B →ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun w := ∑ x : B, w x • lp.single 2 x.1 (1 : ℂ)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]
  norm_map' w := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.norm_sq_eq]
    change RCLike.re ⟪∑ x : B, w x • lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 x.1 1,
      ∑ y : B, w y • lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 y.1 1⟫_ℂ = ∑ i : B, ‖w i‖ ^ 2
    have hdx (x : B) : (∑ y : B, ⟪lp.single 2 x.1 (1 : ℂ),
        w y • lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 y.1 (1 : ℂ)⟫_ℂ) = w x := by
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by
        rw [lp.inner_single_left, lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne
          (E := fun _ : Fin d → ℤ ↦ ℂ) 2 y.1 1 (fun h ↦ hy (Subtype.ext h.symm)),
          smul_zero, inner_zero_right]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
      rw [lp.inner_single_left, lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self,
        smul_eq_mul, mul_one, RCLike.inner_apply, map_one, mul_one]
    rw [sum_inner]; simp_rw [inner_smul_left, inner_sum, hdx, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [RCLike.re_eq_complex_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma boxEmbedding_basisFun {d : ℕ} (B : Finset (Fin d → ℤ)) (x : B) :
    boxEmbedding B (EuclideanSpace.basisFun B ℂ x) = lp.single 2 x.1 (1 : ℂ) := by
  change ∑ y : B, (EuclideanSpace.basisFun B ℂ x) y •
    lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 y.1 1 = _
  rw [EuclideanSpace.basisFun_apply, Finset.sum_eq_single x (fun y _ hy ↦
    by rw [PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hy h).elim, zero_smul])
    (fun h ↦ (h (Finset.mem_univ x)).elim)]; simp

private lemma inner_boxEmbedding {d : ℕ} (B : Finset (Fin d → ℤ))
    (w : EuclideanSpace ℂ B) (v : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    ⟪boxEmbedding B w, v⟫_ℂ = ⟪w, WithLp.toLp 2 (fun x : B ↦ v x.1)⟫_ℂ := by
  change ⟪∑ x : B, w x • lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 x.1 1, v⟫_ℂ = _
  rw [sum_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [inner_smul_left, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
      RCLike.inner_apply, mul_comm]

private lemma re_inner_le_norm_sq_of_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : H →L[ℂ] H} (hP1 : P ≤ 1) (v : H) :
    RCLike.re ⟪v, P v⟫_ℂ ≤ ‖v‖ ^ 2 := by
  have hre := (ContinuousLinearMap.le_def.mp hP1).re_inner_nonneg_right v
  rw [sub_apply, one_apply_eq_self, inner_sub_right, map_sub, inner_self_eq_norm_sq] at hre
  linarith

private lemma nonneg_and_le_one_of_isIdempotentElem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) : 0 ≤ P ∧ P ≤ 1 := by
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint hP_idem).mpr hP_sa), ?_⟩
  have h1mP : IsIdempotentElem (1 - P) := by
    rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, mul_one, one_mul, hP_idem.eq]; abel
  exact ContinuousLinearMap.le_def.mpr
    ((ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint h1mP).mpr
      ((IsSelfAdjoint.one (H →L[ℂ] H)).sub hP_sa))

private lemma pvm_proj_bounds {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Q : TauCeti.ProjValMeasure X H)
    {s : Set X} (hs : MeasurableSet s) : 0 ≤ Q.proj s hs ∧ Q.proj s hs ≤ 1 :=
  nonneg_and_le_one_of_isIdempotentElem (Q.proj_idem s hs) (Q.isSelfAdjoint_proj s hs)

/-- **Delyon–Souillard box trace bound**: if $0 \le P \le 1$ on $\ell^2(\mathbb{Z}^d; \mathbb{C})$
and every $u \in \mathrm{ran}(P)$ solves $(\Delta + V)u = E u$, then
$\sum_{x \in [1, L]^d} \mathrm{Re}\langle \delta_x, P \delta_x \rangle \le 2 d L^{d - 1}$. -/
theorem sum_innerBoxFinset_proj_apply_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (P : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (V : (Fin d → ℤ) → ℝ) (E : ℝ)
    (heq : ∀ u ∈ P.range, ∀ x : Fin d → ℤ,
      (∑ j : Fin d, (u (x + coordUnit d j) + u (x - coordUnit d j))) +
        (V x : ℂ) * u x = (E : ℂ) * u x) :
    ∑ x ∈ innerBoxFinset d L, RCLike.re ⟪lp.single 2 x (1 : ℂ), P (lp.single 2 x (1 : ℂ))⟫_ℂ ≤
      2 * (d : ℝ) * (L : ℝ) ^ (d - 1) := by
  let B := innerBoxFinset d L; let C := collarBoxFinset d L
  let H := lp (fun _ : Fin d → ℤ ↦ ℂ) 2; let E_in := EuclideanSpace ℂ B
  let Ψ : P.range →ₗ[ℂ] E_in := ⟨⟨fun u ↦ WithLp.toLp 2 fun x : B ↦ (u : H) x.1,
    fun _ _ ↦ by ext _; rfl⟩, fun _ _ ↦ by ext _; rfl⟩
  let Φ : P.range →ₗ[ℂ] (C → ℂ) := ⟨⟨fun u x ↦ (u : H) x.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := fun u hu ↦ by
    rw [LinearMap.mem_ker] at hu ⊢; ext x
    exact discreteSchrodinger_box_unique_continuation hd hL V E (u : H) (heq u u.2)
      (fun y hy ↦ congrFun hu ⟨y, hy⟩) x.1 x.2
  let W : Submodule ℂ E_in := LinearMap.range Ψ
  have hW_finrank : Module.finrank ℂ W ≤ C.card := by
    have : Module.Finite ℂ (P.range ⧸ LinearMap.ker Φ) :=
      Module.Finite.equiv Φ.quotKerEquivRange.symm
    change Module.finrank ℂ (LinearMap.range Ψ) ≤ C.card
    rw [← Submodule.range_liftQ (LinearMap.ker Φ) Ψ hker]
    exact (LinearMap.finrank_range_le _).trans (Φ.quotKerEquivRange.finrank_eq ▸
      (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_fintype_fun_eq_card]))
  let ι := boxEmbedding B
  let A : E_in →L[ℂ] E_in := ι.toContinuousLinearMap.adjoint ∘L P ∘L ι.toContinuousLinearMap
  have hP_pos : P.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hP0
  have hA_symm : ∀ x y : E_in, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
    (hP_pos.adjoint_conj ι.toContinuousLinearMap).isSymmetric
  have hsymmP : ∀ a b : H, ⟪P a, b⟫_ℂ = ⟪a, P b⟫_ℂ := hP_pos.isSymmetric
  have hA_orth (v : E_in) (hv : v ∈ Wᗮ) : A v = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    change ⟪A v, ι.toContinuousLinearMap.adjoint (P (ι v))⟫_ℂ = 0
    have hmem : WithLp.toLp 2 (fun x : B ↦ (P (ι (A v))) x.1) ∈ W :=
      ⟨⟨P (ι (A v)), ⟨ι (A v), rfl⟩⟩, rfl⟩
    rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      ← hsymmP (ι (A v)) (ι v), ← inner_conj_symm, inner_boxEmbedding,
      Submodule.inner_left_of_mem_orthogonal hmem hv, map_zero]
  let k := Module.finrank ℂ W; let eW := stdOrthonormalBasis ℂ W
  let u : Fin k → E_in := fun j ↦ (eW j : E_in)
  have hterm (x : B) : ⟪EuclideanSpace.basisFun B ℂ x, A (EuclideanSpace.basisFun B ℂ x)⟫_ℂ =
      ∑ j : Fin k, ⟪A (u j), EuclideanSpace.basisFun B ℂ x⟫_ℂ *
        ⟪EuclideanSpace.basisFun B ℂ x, u j⟫_ℂ := by
    set bx := EuclideanSpace.basisFun B ℂ x
    have horth : ⟪Wᗮ.starProjection bx, A bx⟫_ℂ = 0 := by
      rw [← hA_symm, hA_orth _ (Wᗮ.starProjection_apply_mem bx), inner_zero_left]
    have hproj : W.starProjection bx = ∑ j : Fin k, ⟪u j, bx⟫_ℂ • u j := by
      have h1 := congrArg Subtype.val (eW.sum_repr' (W.orthogonalProjectionOnto bx)).symm
      simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h1
      simpa [Submodule.coe_sum, Submodule.coe_smul,
        Submodule.coe_orthogonalProjectionOnto_apply] using h1
    rw [show ⟪bx, A bx⟫_ℂ = ⟪W.starProjection bx + Wᗮ.starProjection bx, A bx⟫_ℂ from
      congrArg (⟪·, A bx⟫_ℂ) (W.starProjection_add_starProjection_orthogonal bx).symm,
      inner_add_left, horth, add_zero, hproj, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, inner_conj_symm bx (u j), ← hA_symm (u j) bx, mul_comm]
  have hsum_re : ∑ x ∈ B, RCLike.re ⟪lp.single 2 x (1 : ℂ), P (lp.single 2 x (1 : ℂ))⟫_ℂ =
      ∑ j : Fin k, RCLike.re ⟪u j, A (u j)⟫_ℂ := by
    rw [← Finset.sum_coe_sort B, show (∑ x : B, RCLike.re ⟪lp.single 2 x.1 (1 : ℂ),
        P (lp.single 2 x.1 (1 : ℂ))⟫_ℂ) = RCLike.re (∑ x : B,
        ⟪EuclideanSpace.basisFun B ℂ x, A (EuclideanSpace.basisFun B ℂ x)⟫_ℂ) by
      rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
      change _ = ⟪EuclideanSpace.basisFun B ℂ x,
        ι.toContinuousLinearMap.adjoint (P (ι (EuclideanSpace.basisFun B ℂ x)))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
        boxEmbedding_basisFun]]
    simp_rw [hterm]; rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦
      (EuclideanSpace.basisFun B ℂ).sum_inner_mul_inner (A (u j)) (u j), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hA_symm]
  have hbound : ∑ j : Fin k, RCLike.re ⟪u j, A (u j)⟫_ℂ ≤ (k : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ by
      change RCLike.re ⟪u j, ι.toContinuousLinearMap.adjoint (P (ι (u j)))⟫_ℂ ≤ 1
      rw [ContinuousLinearMap.adjoint_inner_right]
      have hnorm : ‖ι (u j)‖ = 1 := by rw [ι.norm_map]; exact eW.orthonormal.1 j
      simpa [hnorm] using re_inner_le_norm_sq_of_le_one hP1 (ι (u j))).trans_eq (by simp)
  exact hsum_re.symm ▸ hbound.trans (by
    exact_mod_cast hW_finrank.trans (card_collarBoxFinset_le hd hL))

/-- Corollary of `sum_innerBoxFinset_proj_apply_le` for orthogonal projections
(`IsIdempotentElem P` and `IsSelfAdjoint P`). -/
theorem sum_innerBoxFinset_proj_apply_le_of_isIdempotentElem {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (P : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) (V : (Fin d → ℤ) → ℝ) (E : ℝ)
    (heq : ∀ u ∈ P.range, ∀ x : Fin d → ℤ,
      (∑ j : Fin d, (u (x + coordUnit d j) + u (x - coordUnit d j))) +
        (V x : ℂ) * u x = (E : ℂ) * u x) :
    ∑ x ∈ innerBoxFinset d L, RCLike.re ⟪lp.single 2 x (1 : ℂ), P (lp.single 2 x (1 : ℂ))⟫_ℂ ≤
      2 * (d : ℝ) * (L : ℝ) ^ (d - 1) :=
  have ⟨hP0, hP1⟩ := nonneg_and_le_one_of_isIdempotentElem hP_idem hP_sa
  sum_innerBoxFinset_proj_apply_le hd hL P hP0 hP1 V E heq

/-! ### 4. Delyon–Souillard Expectation Vanishing Theorem -/

private lemma diagonal_entry_mem_Icc {d : ℕ}
    {Q : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (x : Fin d → ℤ) :
    0 ≤ RCLike.re ⟪lp.single 2 x (1 : ℂ), Q (lp.single 2 x (1 : ℂ))⟫_ℂ ∧
      RCLike.re ⟪lp.single 2 x (1 : ℂ), Q (lp.single 2 x (1 : ℂ))⟫_ℂ ≤ 1 := by
  have h1 := re_inner_le_norm_sq_of_le_one hQ1 (lp.single 2 x (1 : ℂ))
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, one_pow] at h1
  exact ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp hQ0).re_inner_nonneg_right _, h1⟩

/-- **Delyon–Souillard expectation theorem**: under a finite measure $\mathbb{P}$, if
$0 \le P_\omega \le 1$ a.s., every vector in $\mathrm{ran}(P_\omega)$ solves $(\Delta + V_\omega)u
= E u$ a.s., and $\mathbb{E}[\mathrm{Re}\langle \delta_x, P_\omega \delta_x \rangle]$ is
constant in $x \in \mathbb{Z}^d$, then
$\mathbb{E}[\mathrm{Re}\langle \delta_0, P_\omega \delta_0 \rangle] = 0$. -/
theorem delyonSouillard_atom_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {d : ℕ} (hd : 1 ≤ d)
    (P : Ω → lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (V : Ω → (Fin d → ℤ) → ℝ) (E : ℝ)
    (hP_meas : ∀ x : Fin d → ℤ, AEStronglyMeasurable
      (fun ω ↦ RCLike.re ⟪lp.single 2 x (1 : ℂ), P ω (lp.single 2 x (1 : ℂ))⟫_ℂ) ℙ)
    (hP_nonneg : ∀ᵐ ω ∂ℙ, 0 ≤ P ω) (hP_le_one : ∀ᵐ ω ∂ℙ, P ω ≤ 1)
    (hP_eq : ∀ᵐ ω ∂ℙ, ∀ u ∈ (P ω).range, ∀ x : Fin d → ℤ,
      (∑ j : Fin d, (u (x + coordUnit d j) + u (x - coordUnit d j))) +
        (V ω x : ℂ) * u x = (E : ℂ) * u x)
    (hconst : ∀ x : Fin d → ℤ,
      ∫ ω, RCLike.re ⟪lp.single 2 x (1 : ℂ), P ω (lp.single 2 x (1 : ℂ))⟫_ℂ ∂ℙ =
        ∫ ω, RCLike.re ⟪lp.single 2 0 (1 : ℂ), P ω (lp.single 2 0 (1 : ℂ))⟫_ℂ ∂ℙ) :
    ∫ ω, RCLike.re ⟪lp.single 2 0 (1 : ℂ), P ω (lp.single 2 0 (1 : ℂ))⟫_ℂ ∂ℙ = 0 := by
  let f : (Fin d → ℤ) → Ω → ℝ := fun x ω ↦
    RCLike.re ⟪lp.single 2 x (1 : ℂ), P ω (lp.single 2 x (1 : ℂ))⟫_ℂ
  let c : ℝ := ∫ ω, f 0 ω ∂ℙ
  have hint (x : Fin d → ℤ) : Integrable (f x) ℙ := Integrable.mono' (integrable_const (1 : ℝ))
    (hP_meas x) (by filter_upwards [hP_nonneg, hP_le_one] with ω h0 h1; have hI :=
      diagonal_entry_mem_Icc h0 h1 x; rw [Real.norm_eq_abs, abs_of_nonneg hI.1]; exact hI.2)
  have hc_nonneg : 0 ≤ c := integral_nonneg_of_ae (hP_nonneg.mono fun ω h0 ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).re_inner_nonneg_right _)
  have hc_div (L : ℕ) (hL : 1 ≤ L) : c ≤ ℙ.real Set.univ * (2 * (d : ℝ)) * (L : ℝ)⁻¹ := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hbox_le : (L : ℝ) ^ d * c ≤ ℙ.real Set.univ * (2 * (d : ℝ) * (L : ℝ) ^ (d - 1)) := by
      rw [show (L : ℝ) ^ d * c = ∫ ω, (∑ x ∈ innerBoxFinset d L, f x ω) ∂ℙ by
        rw [integral_finsetSum _ fun x _ ↦ hint x]; dsimp only [f]; simp_rw [hconst]
        change _ = ∑ _ ∈ innerBoxFinset d L, c
        rw [Finset.sum_const, card_innerBoxFinset, nsmul_eq_mul, Nat.cast_pow]]
      refine (integral_mono_ae (integrable_finsetSum _ fun x _ ↦ hint x) (integrable_const _) (by
        filter_upwards [hP_nonneg, hP_le_one, hP_eq] with ω h0 h1 heq
        exact sum_innerBoxFinset_proj_apply_le hd hL (P ω) h0 h1 (V ω) E heq)).trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    refine ((le_div_iff₀' (pow_pos hL_pos d)).mpr hbox_le).trans_eq ?_
    rw [show (L : ℝ) ^ d = (L : ℝ) ^ (d - 1) * (L : ℝ) from by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]]
    field_simp [hL_pos.ne', (pow_pos hL_pos (d - 1)).ne']
  have htend : Tendsto (fun L : ℕ ↦ ℙ.real Set.univ * (2 * (d : ℝ)) * (L : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun L : ℕ ↦ ℙ.real Set.univ * (2 * (d : ℝ)) * (L : ℝ)⁻¹) atTop (𝓝 (_ * 0)))
  exact le_antisymm (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hc_div⟩)) hc_nonneg

/-! ### 5. Unbounded Self-Adjoint and Bounded Discrete Schrödinger Specializations -/

/-- For an unbounded self-adjoint operator $A : H \to_{\mathrm{dom}} H$, every vector $u$ in
$\mathrm{ran}(P_A(\{\mu\}))$ lies in $A.\mathrm{domain}$ and satisfies $A u = \mu u$. -/
theorem mem_domain_and_apply_eq_smul_of_mem_range_realSpectralPVM_singleton
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (μ : ℝ) {u : H}
    (hu : u ∈ ((A.realSpectralPVM hA).proj {μ} (measurableSet_singleton μ)).range) :
    ∃ hdom : u ∈ A.domain, A ⟨u, hdom⟩ = (μ : ℂ) • u := by
  set P := A.realSpectralPVM hA
  have hae_eq : ∀ᵐ t ∂(P.diag u), t = μ := by
    rw [MeasureTheory.ae_iff]; simpa [Set.compl_def] using
      (P.proj_apply_eq_self_iff_diag_compl_eq_zero _ u).mp ((P.mem_range_proj_iff _ u).mp hu)
  have hdom : u ∈ A.domain := (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hA u).mpr
    ((integrable_const (μ ^ 2)).congr (hae_eq.mono fun t ht ↦ by rw [ht]))
  refine ⟨hdom, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  have hnorm_sq : ‖A ⟨u, hdom⟩‖ ^ 2 = μ ^ 2 * ‖u‖ ^ 2 := by
    rw [LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hA ⟨u, hdom⟩, integral_congr_ae
      (hae_eq.mono fun t ht ↦ by dsimp only; rw [ht] : (fun t : ℝ ↦ t ^ 2) =ᵐ[_] fun _ ↦ μ ^ 2),
      integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
  have hinner_self : ⟪u, A ⟨u, hdom⟩⟫_ℂ = (μ : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪(⟨u, hdom⟩ : A.domain).1, A ⟨u, hdom⟩⟫_ℂ = _
    rw [LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hA ⟨u, hdom⟩, integral_congr_ae
      (hae_eq.mono fun t ht ↦ by
        dsimp only; rw [ht] : (fun t : ℝ ↦ (t : ℂ)) =ᵐ[_] fun _ ↦ (μ : ℂ)),
      integral_const, P.diag_real_univ, Complex.real_smul, mul_comm]
  have hre : RCLike.re ⟪A ⟨u, hdom⟩, (μ : ℂ) • u⟫_ℂ = μ ^ 2 * ‖u‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm, hinner_self, map_mul (starRingEnd ℂ),
      Complex.conj_ofReal, Complex.conj_ofReal, RCLike.re_eq_complex_re]; norm_cast; ring
  rw [norm_sub_sq (𝕜 := ℂ), hnorm_sq, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, hre]; ring

/-- Converse of `mem_domain_and_apply_eq_smul_of_mem_range_realSpectralPVM_singleton`: every
eigenvector $u \in A.\mathrm{domain}$ with $A u = \mu u$ lies in $\mathrm{ran}(P_A(\{\mu\}))$. -/
theorem mem_range_realSpectralPVM_singleton_of_apply_eq_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (μ : ℝ) {u : A.domain}
    (hu : A u = (μ : ℂ) • (u : H)) :
    (u : H) ∈ ((A.realSpectralPVM hA).proj {μ} (measurableSet_singleton μ)).range := by
  set P := A.realSpectralPVM hA
  rw [P.mem_range_proj_iff (measurableSet_singleton μ),
    P.proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton μ)]
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag (u : H)) :=
    (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hA (u : H)).mp u.2
  have hint_id : Integrable (fun t : ℝ ↦ t) (P.diag (u : H)) :=
    Integrable.mono ((integrable_const (1 : ℝ)).add hint_sq) continuous_id.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
        nlinarith [sq_nonneg (|t| - 1), sq_abs t])
  have hint1 : Integrable (fun t : ℝ ↦ t ^ 2 - (2 * μ) * t) (P.diag (u : H)) :=
    hint_sq.sub (hint_id.const_mul (2 * μ))
  have hfun : (fun t : ℝ ↦ (t - μ) ^ 2) = fun t ↦ (t ^ 2 - (2 * μ) * t) + μ ^ 2 := by ext t; ring
  have hzero_int : ∫ t : ℝ, (t - μ) ^ 2 ∂(P.diag (u : H)) = 0 := by
    rw [hfun, integral_add hint1 (integrable_const (μ ^ 2)),
      integral_sub hint_sq (hint_id.const_mul (2 * μ)), integral_const_mul, integral_const,
      P.diag_real_univ, smul_eq_mul]
    have h1 : ∫ t : ℝ, t ^ 2 ∂(P.diag (u : H)) = ‖(μ : ℂ) • (u : H)‖ ^ 2 := by
      rw [← LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hA u, hu]
    have hre := congrArg RCLike.re (show Complex.ofReal (∫ t : ℝ, t ∂(P.diag (u : H))) =
      ⟪(u : H), A u⟫_ℂ from by
        rw [LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hA u, integral_complex_ofReal])
    rw [RCLike.re_eq_complex_re, Complex.ofReal_re, hu, inner_smul_right,
      inner_self_eq_norm_sq_to_K] at hre
    have h2r : ∫ t : ℝ, t ∂(P.diag (u : H)) = μ * ‖(u : H)‖ ^ 2 := by
      simpa [sq, Complex.mul_re] using hre
    rw [h1, h2r, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hae_eq : ∀ᵐ t ∂(P.diag (u : H)), t = μ :=
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hfun ▸ hint1.add (integrable_const (μ ^ 2)))).mp hzero_int).mono
      fun _ ht ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  rw [MeasureTheory.ae_iff] at hae_eq; simpa [Set.compl_def] using hae_eq

/-- If a self-adjoint operator $A$ on $\ell^2(\mathbb{Z}^d; \mathbb{C})$ acts as $\Delta + V$ on
single-site basis vectors $\delta_x$, then $(A u)(x) = (\Delta u)(x) + V(x) u(x)$ for all
$u \in A.\mathrm{domain}$ and $x \in \mathbb{Z}^d$. -/
theorem apply_eq_discreteSchrodinger_of_single {d : ℕ}
    {A : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hA : IsSelfAdjoint A) (V : (Fin d → ℤ) → ℝ)
    (hsingle : ∀ x : Fin d → ℤ, ∃ hx : lp.single 2 x (1 : ℂ) ∈ A.domain,
      A ⟨lp.single 2 x (1 : ℂ), hx⟩ =
        discreteLaplacian d (lp.single 2 x (1 : ℂ)) + (V x : ℂ) • lp.single 2 x (1 : ℂ))
    (u : A.domain) (x : Fin d → ℤ) :
    A u x = (∑ j : Fin d, (u.1 (x + coordUnit d j) + u.1 (x - coordUnit d j))) +
      (V x : ℂ) * u.1 x := by
  obtain ⟨hx, hAx⟩ := hsingle x
  have hL : ∀ v w, ⟪discreteLaplacian d v, w⟫_ℂ = ⟪v, discreteLaplacian d w⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_discreteLaplacian d)
  rw [show A u x = ⟪lp.single 2 x (1 : ℂ), A u⟫_ℂ by
      rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one],
    ← hA.isFormalAdjoint ⟨lp.single 2 x (1 : ℂ), hx⟩ u, hAx, inner_add_left, inner_smul_left,
    Complex.conj_ofReal, hL, lp.inner_single_left, lp.inner_single_left, RCLike.inner_apply,
    RCLike.inner_apply, map_one, mul_one, mul_one, discreteLaplacian_apply]

private lemma unbounded_eigenvec_eq {d : ℕ}
    {H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (V : (Fin d → ℤ) → ℝ) (E : ℝ)
    (hact : ∀ (u : H.domain) (x : Fin d → ℤ),
      H u x = (∑ j : Fin d, (u.1 (x + coordUnit d j) + u.1 (x - coordUnit d j))) +
        (V x : ℂ) * u.1 x)
    {u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hu : u ∈ ((H.realSpectralPVM hH).proj {E} (measurableSet_singleton E)).range) (x : Fin d → ℤ) :
    (∑ j : Fin d, (u (x + coordUnit d j) + u (x - coordUnit d j))) +
      (V x : ℂ) * u x = (E : ℂ) * u x := by
  obtain ⟨hdom, hEu⟩ := mem_domain_and_apply_eq_smul_of_mem_range_realSpectralPVM_singleton hH E hu
  have hux := (hact ⟨u, hdom⟩ x).symm.trans (congrArg (fun v : _ ↦ v x) hEu)
  rwa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hux

/-- Box trace bound for the singleton spectral projection of an unbounded self-adjoint discrete
Schrödinger operator on $\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
theorem sum_innerBoxFinset_realSpectralPVM_singleton_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (V : (Fin d → ℤ) → ℝ) (E : ℝ)
    (hact : ∀ (u : H.domain) (x : Fin d → ℤ),
      H u x = (∑ j : Fin d, (u.1 (x + coordUnit d j) + u.1 (x - coordUnit d j))) +
        (V x : ℂ) * u.1 x) :
    ∑ x ∈ innerBoxFinset d L, RCLike.re ⟪lp.single 2 x (1 : ℂ),
      ((H.realSpectralPVM hH).proj {E} (measurableSet_singleton E)) (lp.single 2 x (1 : ℂ))⟫_ℂ ≤
        2 * (d : ℝ) * (L : ℝ) ^ (d - 1) :=
  sum_innerBoxFinset_proj_apply_le_of_isIdempotentElem hd hL _
    ((H.realSpectralPVM hH).proj_idem _ _) ((H.realSpectralPVM hH).isSelfAdjoint_proj _ _)
    V E fun _ hu x ↦ unbounded_eigenvec_eq hH V E hact hu x

/-- **Unbounded Delyon–Souillard theorem**: expectation of the singleton spectral weight vanishes
for stationary random unbounded self-adjoint discrete Schrödinger operators. -/
theorem delyonSouillard_realSpectralPVM_singleton_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {d : ℕ} (hd : 1 ≤ d)
    (H : Ω → lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : ∀ ω, IsSelfAdjoint (H ω)) (V : Ω → (Fin d → ℤ) → ℝ) (E : ℝ)
    (hact : ∀ᵐ ω ∂ℙ, ∀ (u : (H ω).domain) (x : Fin d → ℤ),
      H ω u x = (∑ j : Fin d, (u.1 (x + coordUnit d j) + u.1 (x - coordUnit d j))) +
        (V ω x : ℂ) * u.1 x)
    (hmeas : ∀ x : Fin d → ℤ, AEStronglyMeasurable (fun ω ↦ RCLike.re ⟪lp.single 2 x (1 : ℂ),
      (((H ω).realSpectralPVM (hH ω)).proj {E} (measurableSet_singleton E))
        (lp.single 2 x (1 : ℂ))⟫_ℂ) ℙ)
    (hconst : ∀ x : Fin d → ℤ, ∫ ω, RCLike.re ⟪lp.single 2 x (1 : ℂ),
        (((H ω).realSpectralPVM (hH ω)).proj {E} (measurableSet_singleton E))
          (lp.single 2 x (1 : ℂ))⟫_ℂ ∂ℙ =
      ∫ ω, RCLike.re ⟪lp.single 2 0 (1 : ℂ), (((H ω).realSpectralPVM (hH ω)).proj {E}
        (measurableSet_singleton E)) (lp.single 2 0 (1 : ℂ))⟫_ℂ ∂ℙ) :
    ∫ ω, RCLike.re ⟪lp.single 2 0 (1 : ℂ), (((H ω).realSpectralPVM (hH ω)).proj {E}
      (measurableSet_singleton E)) (lp.single 2 0 (1 : ℂ))⟫_ℂ ∂ℙ = 0 :=
  delyonSouillard_atom_eq_zero hd _ V E hmeas
    (Eventually.of_forall fun ω ↦ (pvm_proj_bounds ((H ω).realSpectralPVM _) _).1)
    (Eventually.of_forall fun ω ↦ (pvm_proj_bounds ((H ω).realSpectralPVM _) _).2)
    (by filter_upwards [hact] with ω hω _ hu x; exact unbounded_eigenvec_eq (hH ω) (V ω) E hω hu x)
    hconst

private lemma ae_proj_eq_zero_of_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {d : ℕ}
    (P : Ω → lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hP_idem : ∀ ω, IsIdempotentElem (P ω)) (hP_sa : ∀ ω, IsSelfAdjoint (P ω))
    (hP_meas : ∀ x : Fin d → ℤ, AEStronglyMeasurable
      (fun ω ↦ RCLike.re ⟪lp.single 2 x (1 : ℂ), P ω (lp.single 2 x (1 : ℂ))⟫_ℂ) ℙ)
    (hzero : ∀ x : Fin d → ℤ,
      ∫ ω, RCLike.re ⟪lp.single 2 x (1 : ℂ), P ω (lp.single 2 x (1 : ℂ))⟫_ℂ ∂ℙ = 0) :
    ∀ᵐ ω ∂ℙ, P ω = 0 := by
  have hsingle (x : Fin d → ℤ) : ∀ᵐ ω ∂ℙ, P ω (lp.single 2 x (1 : ℂ)) = 0 := by
    have h01 ω := nonneg_and_le_one_of_isIdempotentElem (hP_idem ω) (hP_sa ω)
    have hint : Integrable (fun ω ↦
        RCLike.re ⟪lp.single 2 x (1 : ℂ), P ω (lp.single 2 x (1 : ℂ))⟫_ℂ) ℙ :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hP_meas x) (Eventually.of_forall fun ω ↦ by
        have hI := diagonal_entry_mem_Icc (h01 ω).1 (h01 ω).2 x
        rw [Real.norm_eq_abs, abs_of_nonneg hI.1]; exact hI.2)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦
      (diagonal_entry_mem_Icc (h01 ω).1 (h01 ω).2 x).1) hint).mp (hzero x)] with ω hω
    have hs : ⟪P ω (lp.single 2 x (1 : ℂ)), P ω (lp.single 2 x (1 : ℂ))⟫_ℂ =
        ⟪lp.single 2 x (1 : ℂ), P ω (P ω (lp.single 2 x (1 : ℂ)))⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hP_sa ω) _ _
    have hidem : P ω (P ω (lp.single 2 x (1 : ℂ))) = P ω (lp.single 2 x (1 : ℂ)) :=
      ContinuousLinearMap.ext_iff.mp (hP_idem ω).eq _
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_eq_re_inner (𝕜 := ℂ), hs, hidem]; exact hω
  filter_upwards [ae_all_iff.mpr hsingle] with ω hω
  exact lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := 2)) fun x ↦
    ContinuousLinearMap.ext_ring (by simpa using hω x)

/-- **Almost-sure absence of a fixed eigenvalue** for stationary random unbounded self-adjoint
discrete Schrödinger operators: $P_{H_\omega}(\{E\}) = 0$ $\mathbb{P}$-almost surely. -/
theorem ae_realSpectralPVM_singleton_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {d : ℕ} (hd : 1 ≤ d)
    (H : Ω → lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : ∀ ω, IsSelfAdjoint (H ω)) (V : Ω → (Fin d → ℤ) → ℝ) (E : ℝ)
    (hact : ∀ᵐ ω ∂ℙ, ∀ (u : (H ω).domain) (x : Fin d → ℤ),
      H ω u x = (∑ j : Fin d, (u.1 (x + coordUnit d j) + u.1 (x - coordUnit d j))) +
        (V ω x : ℂ) * u.1 x)
    (hmeas : ∀ x : Fin d → ℤ, AEStronglyMeasurable (fun ω ↦ RCLike.re ⟪lp.single 2 x (1 : ℂ),
      (((H ω).realSpectralPVM (hH ω)).proj {E} (measurableSet_singleton E))
        (lp.single 2 x (1 : ℂ))⟫_ℂ) ℙ)
    (hconst : ∀ x : Fin d → ℤ, ∫ ω, RCLike.re ⟪lp.single 2 x (1 : ℂ),
        (((H ω).realSpectralPVM (hH ω)).proj {E} (measurableSet_singleton E))
          (lp.single 2 x (1 : ℂ))⟫_ℂ ∂ℙ =
      ∫ ω, RCLike.re ⟪lp.single 2 0 (1 : ℂ), (((H ω).realSpectralPVM (hH ω)).proj {E}
        (measurableSet_singleton E)) (lp.single 2 0 (1 : ℂ))⟫_ℂ ∂ℙ) :
    ∀ᵐ ω ∂ℙ, ((H ω).realSpectralPVM (hH ω)).proj {E} (measurableSet_singleton E) = 0 :=
  have h0 := delyonSouillard_realSpectralPVM_singleton_eq_zero hd H hH V E hact hmeas hconst
  ae_proj_eq_zero_of_integral_zero _ (fun ω ↦ ((H ω).realSpectralPVM _).proj_idem _ _)
    (fun ω ↦ ((H ω).realSpectralPVM _).isSelfAdjoint_proj _ _) hmeas fun x ↦ (hconst x).trans h0

private lemma mem_ker_sub_smul_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (z : ℂ) (u : H) :
    u ∈ (T - z • ContinuousLinearMap.id ℂ H).ker ↔ T u = z • u := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero]

private lemma discreteSchrodinger_eigenvec_eq {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) (E : ℝ)
    {u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hu : u ∈ (((discreteSchrodinger V).realSpectralPVM
      (isSelfAdjoint_discreteSchrodinger V)).proj {E} (measurableSet_singleton E)).range)
    (x : Fin d → ℤ) :
    (∑ j : Fin d, (u (x + coordUnit d j) + u (x - coordUnit d j))) +
      ((V x : ℝ) : ℂ) * u x = (E : ℂ) * u x := by
  rw [← ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton _ _ E,
    mem_ker_sub_smul_id] at hu
  have hux := congrArg (fun v : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↦ v x) hu
  rwa [discreteSchrodinger_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hux

/-- Box trace bound for the singleton spectral projection of a bounded `discreteSchrodinger V`
operator. -/
theorem sum_innerBoxFinset_discreteSchrodinger_proj_apply_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) (E : ℝ) :
    ∑ x ∈ innerBoxFinset d L, RCLike.re ⟪lp.single 2 x (1 : ℂ),
      (((discreteSchrodinger V).realSpectralPVM (isSelfAdjoint_discreteSchrodinger V)).proj {E}
        (measurableSet_singleton E)) (lp.single 2 x (1 : ℂ))⟫_ℂ ≤
        2 * (d : ℝ) * (L : ℝ) ^ (d - 1) :=
  sum_innerBoxFinset_proj_apply_le_of_isIdempotentElem hd hL _
    (((discreteSchrodinger V).realSpectralPVM _).proj_idem _ _)
    (((discreteSchrodinger V).realSpectralPVM _).isSelfAdjoint_proj _ _)
    V E fun _ hu x ↦ discreteSchrodinger_eigenvec_eq V E hu x

/-- **Bounded Delyon–Souillard expectation theorem**: expectation of the singleton spectral weight
vanishes for stationary random bounded `discreteSchrodinger (V ω)` operators. -/
theorem delyonSouillard_discreteSchrodinger_atom_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {d : ℕ} (hd : 1 ≤ d)
    (V : Ω → lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) (E : ℝ)
    (hmeas : ∀ x : Fin d → ℤ, AEStronglyMeasurable (fun ω ↦ RCLike.re ⟪lp.single 2 x (1 : ℂ),
      (((discreteSchrodinger (V ω)).realSpectralPVM
        (isSelfAdjoint_discreteSchrodinger (V ω))).proj {E} (measurableSet_singleton E))
        (lp.single 2 x (1 : ℂ))⟫_ℂ) ℙ)
    (hconst : ∀ x : Fin d → ℤ, ∫ ω, RCLike.re ⟪lp.single 2 x (1 : ℂ),
      (((discreteSchrodinger (V ω)).realSpectralPVM (isSelfAdjoint_discreteSchrodinger (V ω))).proj
        {E} (measurableSet_singleton E)) (lp.single 2 x (1 : ℂ))⟫_ℂ ∂ℙ =
      ∫ ω, RCLike.re ⟪lp.single 2 0 (1 : ℂ), (((discreteSchrodinger (V ω)).realSpectralPVM
        (isSelfAdjoint_discreteSchrodinger (V ω))).proj {E} (measurableSet_singleton E))
        (lp.single 2 0 (1 : ℂ))⟫_ℂ ∂ℙ) :
    ∫ ω, RCLike.re ⟪lp.single 2 0 (1 : ℂ), (((discreteSchrodinger (V ω)).realSpectralPVM
      (isSelfAdjoint_discreteSchrodinger (V ω))).proj {E} (measurableSet_singleton E))
      (lp.single 2 0 (1 : ℂ))⟫_ℂ ∂ℙ = 0 := by
  have h01 ω := pvm_proj_bounds ((discreteSchrodinger (V ω)).realSpectralPVM
    (isSelfAdjoint_discreteSchrodinger (V ω))) (measurableSet_singleton E)
  exact delyonSouillard_atom_eq_zero hd _ (fun ω x ↦ V ω x) E hmeas
    (Eventually.of_forall fun ω ↦ (h01 ω).1) (Eventually.of_forall fun ω ↦ (h01 ω).2)
    (Eventually.of_forall fun ω _ hu x ↦ discreteSchrodinger_eigenvec_eq (V ω) E hu x) hconst

/-- **Almost-sure absence of a fixed eigenvalue** for stationary random bounded
`discreteSchrodinger (V ω)` operators. -/
theorem ae_ker_discreteSchrodinger_sub_smul_eq_bot {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {d : ℕ} (hd : 1 ≤ d)
    (V : Ω → lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) (E : ℝ)
    (hmeas : ∀ x : Fin d → ℤ, AEStronglyMeasurable (fun ω ↦ RCLike.re ⟪lp.single 2 x (1 : ℂ),
      (((discreteSchrodinger (V ω)).realSpectralPVM
        (isSelfAdjoint_discreteSchrodinger (V ω))).proj {E} (measurableSet_singleton E))
        (lp.single 2 x (1 : ℂ))⟫_ℂ) ℙ)
    (hconst : ∀ x : Fin d → ℤ, ∫ ω, RCLike.re ⟪lp.single 2 x (1 : ℂ),
      (((discreteSchrodinger (V ω)).realSpectralPVM (isSelfAdjoint_discreteSchrodinger (V ω))).proj
        {E} (measurableSet_singleton E)) (lp.single 2 x (1 : ℂ))⟫_ℂ ∂ℙ =
      ∫ ω, RCLike.re ⟪lp.single 2 0 (1 : ℂ), (((discreteSchrodinger (V ω)).realSpectralPVM
        (isSelfAdjoint_discreteSchrodinger (V ω))).proj {E} (measurableSet_singleton E))
        (lp.single 2 0 (1 : ℂ))⟫_ℂ ∂ℙ) :
    ∀ᵐ ω ∂ℙ, (discreteSchrodinger (V ω) - (E : ℂ) • ContinuousLinearMap.id ℂ _).ker = ⊥ := by
  have h0 := delyonSouillard_discreteSchrodinger_atom_eq_zero hd V E hmeas hconst
  have hae := ae_proj_eq_zero_of_integral_zero _
    (fun ω ↦ ((discreteSchrodinger (V ω)).realSpectralPVM _).proj_idem _ _)
    (fun ω ↦ ((discreteSchrodinger (V ω)).realSpectralPVM _).isSelfAdjoint_proj _ _)
    hmeas fun x ↦ (hconst x).trans h0
  filter_upwards [hae] with ω hω
  rw [ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton _
    (isSelfAdjoint_discreteSchrodinger (V ω)) E, hω]; simp

private lemma discreteLaplacian_eq_discreteSchrodinger_zero (d : ℕ) :
    discreteLaplacian d = discreteSchrodinger (0 : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) := by
  ext ψ n; simp [discreteLaplacian_apply, discreteSchrodinger_apply]

private lemma commute_latticeShift_discreteLaplacian (d : ℕ) (m : Fin d → ℤ) :
    Commute (latticeShift d m).toLinearIsometry.toContinuousLinearMap (discreteLaplacian d) := by
  ext ψ n
  change latticeShift d m (discreteLaplacian d ψ) n = discreteLaplacian d (latticeShift d m ψ) n
  simp only [latticeShift_apply, discreteLaplacian_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_right_comm, sub_add_eq_add_sub]

/-- **Deterministic witness ($d \ge 1$, $V = 0$)**: the singleton spectral projection of
`discreteLaplacian d` vanishes for every energy $E \in \mathbb{R}$. -/
theorem discreteLaplacian_realSpectralPVM_singleton_eq_zero {d : ℕ} (hd : 1 ≤ d) (E : ℝ) :
    ((discreteLaplacian d).realSpectralPVM (isSelfAdjoint_discreteLaplacian d)).proj {E}
      (measurableSet_singleton E) = 0 := by
  let V : Unit → lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤ := fun _ ↦ 0
  let P := ((discreteLaplacian d).realSpectralPVM (isSelfAdjoint_discreteLaplacian d)).proj
    {E} (measurableSet_singleton E)
  have hsingle_eq (x : Fin d → ℤ) : ⟪lp.single 2 x (1 : ℂ), P (lp.single 2 x (1 : ℂ))⟫_ℂ =
      ⟪lp.single 2 0 (1 : ℂ), P (lp.single 2 0 (1 : ℂ))⟫_ℂ := by
    have := (isSelfAdjoint_discreteLaplacian d).isStarNormal
    have hcp : Commute (latticeShift d (-x)).toLinearIsometry.toContinuousLinearMap P := by
      dsimp only [P]; rw [ContinuousLinearMap.realSpectralPVM_proj]
      exact ((discreteLaplacian d).forall_commute_spectralPVM_proj_iff _).2
        (commute_latticeShift_discreteLaplacian d (-x)) _ _
    have hc := ContinuousLinearMap.ext_iff.mp hcp.eq (lp.single 2 0 (1 : ℂ))
    change latticeShift d (-x) (P (lp.single 2 0 1)) = P (latticeShift d (-x) (lp.single 2 0 1))
      at hc
    rw [show lp.single 2 x (1 : ℂ) = latticeShift d (-x) (lp.single 2 0 1) by simp, ← hc,
      (latticeShift d (-x)).inner_map_map]
  have hV_eq (ω : Unit) : ((discreteSchrodinger (V ω)).realSpectralPVM
      (isSelfAdjoint_discreteSchrodinger (V ω))).proj {E} (measurableSet_singleton E) = P := by
    congr 1; congr 1; exact (discreteLaplacian_eq_discreteSchrodinger_zero d).symm
  have hae := ae_ker_discreteSchrodinger_sub_smul_eq_bot (ℙ := Measure.dirac ()) hd V E
    (fun x ↦ by simp_rw [hV_eq]; exact aestronglyMeasurable_const)
    (fun x ↦ by simp_rw [hV_eq, hsingle_eq x])
  rw [ae_dirac_eq] at hae
  have hker : (discreteLaplacian d - (E : ℂ) • ContinuousLinearMap.id ℂ _).ker = ⊥ := by
    simpa [discreteLaplacian_eq_discreteSchrodinger_zero d] using hae
  rw [ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton _
    (isSelfAdjoint_discreteLaplacian d) E] at hker
  refine ContinuousLinearMap.ext fun ψ ↦ ?_; have hmem : P ψ ∈ P.range := ⟨ψ, rfl⟩
  rw [hker, Submodule.mem_bot] at hmem; exact hmem

/-- **Deterministic witness**: `discreteLaplacian d` ($d \ge 1$) has no complex eigenvalues. -/
theorem ker_discreteLaplacian_sub_smul_eq_bot {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    (discreteLaplacian d - z • ContinuousLinearMap.id ℂ _).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu; by_contra hu0
  have hz_im : z.im = 0 := by
    have hin : ⟪u, discreteLaplacian d u⟫_ℂ = ⟪discreteLaplacian d u, u⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_discreteLaplacian d) u u).symm
    rw [(mem_ker_sub_smul_id _ z u).mp hu, inner_smul_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K] at hin
    have hnorm : (‖u‖ : ℂ) ^ 2 ≠ 0 := by simp [hu0]
    have hconj := congrArg Complex.im (mul_right_cancel₀ hnorm hin.symm)
    simp only [Complex.conj_im] at hconj; linarith
  have hker_real : (discreteLaplacian d - (z.re : ℂ) • ContinuousLinearMap.id ℂ _).ker = ⊥ := by
    rw [ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton _
      (isSelfAdjoint_discreteLaplacian d) z.re,
      discreteLaplacian_realSpectralPVM_singleton_eq_zero hd z.re]; simp
  rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz_im]), hker_real,
    Submodule.mem_bot] at hu; exact hu0 hu

/-- **Deterministic 1D witness**: `discreteLaplacian 1` on $\ell^2(\mathbb{Z}^1; \mathbb{C})$ has
no eigenvalues. -/
theorem ker_discreteLaplacian_finOne_sub_smul_eq_bot (z : ℂ) :
    (discreteLaplacian 1 - z • ContinuousLinearMap.id ℂ _).ker = ⊥ :=
  ker_discreteLaplacian_sub_smul_eq_bot (le_refl 1) z

/-- **Deterministic $\mathbb{Z}$ witness**: the free Jacobi/Schrödinger operator
`JacobiOperator.discreteSchrodinger 0` on $\ell^2(\mathbb{Z}; \mathbb{C})$ has no eigenvalues. -/
theorem ker_jacobi_discreteSchrodinger_zero_sub_smul_eq_bot (z : ℂ) :
    (JacobiOperator.discreteSchrodinger (0 : lp (fun _ : ℤ ↦ ℝ) ⊤) -
      z • ContinuousLinearMap.id ℂ _).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  have hconj := l2FinOneEquiv_conj_discreteSchrodinger (0 : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤)
  rw [show reindexPotentialFinOne (0 : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤) = 0 by ext _; simp,
    ← discreteLaplacian_eq_discreteSchrodinger_zero] at hconj
  have h1 := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] _ ↦ l2FinOneEquiv.symm (T u)) hconj
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply] at h1
  change l2FinOneEquiv.symm (l2FinOneEquiv ((discreteLaplacian 1) (l2FinOneEquiv.symm u))) =
    l2FinOneEquiv.symm ((JacobiOperator.discreteSchrodinger 0) u) at h1
  rw [l2FinOneEquiv.symm_apply_apply, (mem_ker_sub_smul_id _ z u).mp hu, map_smul] at h1
  have hmem := (mem_ker_sub_smul_id (discreteLaplacian 1) z (l2FinOneEquiv.symm u)).mpr h1
  rw [ker_discreteLaplacian_finOne_sub_smul_eq_bot z, Submodule.mem_bot] at hmem
  exact l2FinOneEquiv.symm.injective (hmem.trans (map_zero _).symm)

end PeriodicSchrodinger
