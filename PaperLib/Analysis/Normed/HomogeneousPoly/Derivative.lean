module

public import PaperLib.Analysis.Normed.HomogeneousPoly.AronBerner
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Iterated Fréchet Derivatives of Continuous Homogeneous Polynomials

Smoothness and iterated Fréchet derivative calculus for continuous `m`-homogeneous polynomials
between normed spaces under standard Lean axioms. Given a continuous `m`-multilinear map
`A : E [×m]→L[𝕜] F` and `k ≤ m`, we construct the bundled left-constant partial evaluation
`PaperLib.ContinuousMultilinearMap.curryConstLeft hkm A x : E [×k]→L[𝕜] F` fixing the first
`m - k` coordinates at `x`, establish its operator norm bound and preservation of
coordinate-permutation symmetry, and prove the exact falling-factorial formula for the `k`-th
iterated Fréchet derivative of the diagonal `z ↦ A(z,…,z)` when `A` is symmetric
(`PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_of_symm`), together with vanishing for
`m < k` (`PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_eq_zero_of_lt`).

Passing to `PaperLib.ContinuousHomogeneousPoly`, we deduce analytic and smooth regularity
`ContDiff 𝕜 n P` for every `n : WithTop ℕ∞`, define the `k`-th polynomial Fréchet derivative
`polyDeriv k P x : ContinuousHomogeneousPoly 𝕜 k E F` (`\hat{d}^k P(x)`), establish linearity in
`P`, post-composition compatibility with continuous linear maps, degree bounds, Taylor vanishing at
the origin for `k < m`, the explicit monomial derivative formula on `ofFunctional`, and—over `ℝ` or
`ℂ`—the symmetric polarization identities `iteratedFDeriv_eq_descFactorial_smul_polarize`,
`polarize_polyDeriv`, and `norm_polyDeriv_le`, concluded by a concrete `[Nontrivial]` benchmark on
`ℝ`.

## Main declarations

- `PaperLib.ContinuousMultilinearMap.curryConstLeft`,
  `PaperLib.ContinuousMultilinearMap.curryConstLeft_def`,
  `PaperLib.ContinuousMultilinearMap.curryConstLeft_apply`,
  `PaperLib.ContinuousMultilinearMap.norm_curryConstLeft_le`,
  `PaperLib.ContinuousMultilinearMap.curryConstLeft_domDomCongr`,
  `PaperLib.ContinuousMultilinearMap.curryConstLeft_self`,
  `PaperLib.ContinuousMultilinearMap.curryConstLeft_zero_of_lt`,
  `PaperLib.ContinuousMultilinearMap.curryConstLeft_eq_zero_of_pair`,
  `PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_eq_zero_of_lt`,
  `PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_zero_of_lt`,
  `PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_of_symm`.
- `PaperLib.ContinuousHomogeneousPoly.contDiff`,
  `PaperLib.ContinuousHomogeneousPoly.differentiable`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_def`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_apply`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_zero_deg`,
  `PaperLib.ContinuousHomogeneousPoly.iteratedFDeriv_eq_zero_of_lt`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_eq_zero_of_lt`,
  `PaperLib.ContinuousHomogeneousPoly.iteratedFDeriv_zero_pt_of_lt`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_zero_pt_of_lt`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_self`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_zero`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_add`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_neg`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_sub`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_smul`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_sum`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_compCLM`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_ofFunctional`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_pred_ofFunctional`,
  `PaperLib.ContinuousHomogeneousPoly.iteratedFDeriv_eq_descFactorial_smul_polarize`,
  `PaperLib.ContinuousHomogeneousPoly.iteratedFDeriv_eq_factorial_div_smul_polarize`,
  `PaperLib.ContinuousHomogeneousPoly.polarize_polyDeriv`,
  `PaperLib.ContinuousHomogeneousPoly.polarize_polyDeriv_eq_descFactorial_smul`,
  `PaperLib.ContinuousHomogeneousPoly.polarize_polyDeriv_eq_factorial_div_smul`,
  `PaperLib.ContinuousHomogeneousPoly.norm_polyDeriv_le`,
  `PaperLib.ContinuousHomogeneousPoly.norm_polyDeriv_le_polarConst`,
  `PaperLib.ContinuousHomogeneousPoly.polyDeriv_cubic_real_benchmark`.
-/

public section
noncomputable section

namespace PaperLib

open Finset
open scoped BigOperators ContDiff

/-! ### Part 1: Left-constant partial evaluation and diagonal derivatives of multilinear maps -/

namespace ContinuousMultilinearMap

open _root_.ContinuousMultilinearMap

private lemma append_update_right_cast {α : Type*} {k m : ℕ} [DecidableEq (Fin k)]
    (hkm : k ≤ m) (u : Fin (m - k) → α) (y : Fin k → α) (i : Fin k) (v : α) :
    Fin.append u (Function.update y i v) ∘ Fin.cast (Nat.sub_add_cancel hkm).symm =
      Function.update (Fin.append u y ∘ Fin.cast (Nat.sub_add_cancel hkm).symm)
        (Fin.cast (Nat.sub_add_cancel hkm) (Fin.natAdd (m - k) i)) v := by
  ext j
  set w : Fin ((m - k) + k) := Fin.cast (Nat.sub_add_cancel hkm).symm j
  have hj : j = Fin.cast (Nat.sub_add_cancel hkm) w := by simp [w]
  rw [hj]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) w
  · have hne : Fin.cast (Nat.sub_add_cancel hkm) (Fin.castAdd k a) ≠
        Fin.cast (Nat.sub_add_cancel hkm) (Fin.natAdd (m - k) i) := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp [Function.update_of_ne hne]
  · by_cases hbi : b = i
    · subst hbi; simp
    · have hne : Fin.cast (Nat.sub_add_cancel hkm) (Fin.natAdd (m - k) b) ≠
          Fin.cast (Nat.sub_add_cancel hkm) (Fin.natAdd (m - k) i) := by
        intro heq
        apply hbi
        ext
        have hval := congrArg Fin.val heq
        simp only [Fin.val_cast, Fin.val_natAdd] at hval
        omega
      simp [Function.update_of_ne hne, Function.update_of_ne hbi]

section CurryConstLeft

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma norm_append_const_cast_le {k m : ℕ} (hkm : k ≤ m)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) (y : Fin k → E) :
    ‖A (Fin.append (fun _ : Fin (m - k) ↦ x) y ∘ Fin.cast (Nat.sub_add_cancel hkm).symm)‖ ≤
      (‖A‖ * ‖x‖ ^ (m - k)) * ∏ i : Fin k, ‖y i‖ := by
  refine (A.le_opNorm _).trans_eq ?_
  have hprod : (∏ j : Fin m,
      ‖(Fin.append (fun _ : Fin (m - k) ↦ x) y ∘ Fin.cast (Nat.sub_add_cancel hkm).symm) j‖) =
      (‖x‖ ^ (m - k)) * ∏ i : Fin k, ‖y i‖ := by
    rw [← (finCongr (Nat.sub_add_cancel hkm)).prod_comp]
    simp [Fin.prod_univ_add]
  rw [hprod, mul_assoc]

/-- Bundled left-constant partial evaluation of `A : E [×m]→L[𝕜] F` for `k ≤ m`: fixing the first
`m - k` coordinates at `x : E` yields a continuous `k`-multilinear map sending `y : Fin k → E` to
`A (x, …, x, y₀, …, y_{k-1})`. -/
def curryConstLeft {k m : ℕ} (hkm : k ≤ m)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin k ↦ E) F :=
  MultilinearMap.mkContinuous
    { toFun := fun y ↦
        A (Fin.append (fun _ : Fin (m - k) ↦ x) y ∘ Fin.cast (Nat.sub_add_cancel hkm).symm)
      map_update_add' := fun y i v₁ v₂ ↦ by
        rw [append_update_right_cast hkm (fun _ : Fin (m - k) ↦ x) y i (v₁ + v₂),
          append_update_right_cast hkm (fun _ : Fin (m - k) ↦ x) y i v₁,
          append_update_right_cast hkm (fun _ : Fin (m - k) ↦ x) y i v₂]
        exact A.map_update_add _ _ v₁ v₂
      map_update_smul' := fun y i c v ↦ by
        rw [append_update_right_cast hkm (fun _ : Fin (m - k) ↦ x) y i (c • v),
          append_update_right_cast hkm (fun _ : Fin (m - k) ↦ x) y i v]
        exact A.map_update_smul _ _ c v }
    (‖A‖ * ‖x‖ ^ (m - k)) (norm_append_const_cast_le hkm A x)

/-- Function-level defining formula for `curryConstLeft`. -/
theorem curryConstLeft_def {k m : ℕ} (hkm : k ≤ m)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) :
    ⇑(curryConstLeft hkm A x) =
      fun y ↦ A (Fin.append (fun _ : Fin (m - k) ↦ x) y ∘ Fin.cast (Nat.sub_add_cancel hkm).symm) :=
  (rfl)

@[simp, grind =]
theorem curryConstLeft_apply {k m : ℕ} (hkm : k ≤ m)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) (y : Fin k → E) :
    curryConstLeft hkm A x y =
      A (Fin.append (fun _ : Fin (m - k) ↦ x) y ∘ Fin.cast (Nat.sub_add_cancel hkm).symm) :=
  (rfl)

/-- Operator norm bound `‖curryConstLeft hkm A x‖ ≤ ‖A‖ * ‖x‖ ^ (m - k)`. -/
theorem norm_curryConstLeft_le {k m : ℕ} (hkm : k ≤ m)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) :
    ‖curryConstLeft hkm A x‖ ≤ ‖A‖ * ‖x‖ ^ (m - k) :=
  MultilinearMap.mkContinuous_norm_le _
    (mul_nonneg (norm_nonneg A) (pow_nonneg (norm_nonneg x) _))
    (norm_append_const_cast_le hkm A x)

/-- If `A` is invariant under all coordinate permutations of `Fin m`, then `curryConstLeft hkm A x`
is invariant under all coordinate permutations of `Fin k`. -/
theorem curryConstLeft_domDomCongr {k m : ℕ} (hkm : k ≤ m)
    {A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F}
    (hsym : ∀ σ : Equiv.Perm (Fin m), A.domDomCongr σ = A) (x : E) (τ : Equiv.Perm (Fin k)) :
    (curryConstLeft hkm A x).domDomCongr τ = curryConstLeft hkm A x := by
  ext y
  rw [domDomCongr_apply, curryConstLeft_apply, curryConstLeft_apply]
  let σ₀ : Equiv.Perm (Fin ((m - k) + k)) :=
    finSumFinEquiv.symm.trans (((Equiv.refl (Fin (m - k))).sumCongr τ).trans finSumFinEquiv)
  let σ : Equiv.Perm (Fin m) :=
    (finCongr (Nat.sub_add_cancel hkm).symm).trans
      (σ₀.trans (finCongr (Nat.sub_add_cancel hkm)))
  have hcomp :
      (Fin.append (fun _ : Fin (m - k) ↦ x) fun i ↦ y (τ i)) ∘
          Fin.cast (Nat.sub_add_cancel hkm).symm =
        (Fin.append (fun _ : Fin (m - k) ↦ x) y ∘ Fin.cast (Nat.sub_add_cancel hkm).symm) ∘ σ := by
    ext j
    set w : Fin ((m - k) + k) := Fin.cast (Nat.sub_add_cancel hkm).symm j
    change Fin.append (fun _ : Fin (m - k) ↦ x) (fun i ↦ y (τ i)) w =
      Fin.append (fun _ : Fin (m - k) ↦ x) y (σ₀ w)
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) w
    · simp [σ₀]
    · simp [σ₀]
  rw [hcomp]
  exact DFunLike.congr_fun (hsym σ) _

/-- At `k = m`, `curryConstLeft` recovers `A` identically. -/
@[simp]
theorem curryConstLeft_self {m : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F)
    (x : E) :
    curryConstLeft (le_refl m) A x = A := by
  ext y
  rw [curryConstLeft_apply]
  congr 1
  ext j
  have hj : Fin.cast (Nat.sub_add_cancel (le_refl m)).symm j =
      Fin.natAdd (m - m) (Fin.cast rfl j) := by
    ext; simp
  rw [Function.comp_apply, hj, Fin.append_right, Fin.cast_eq_self]

/-- For `k < m`, fixing the first `m - k ≥ 1` coordinates at `0` annihilates `curryConstLeft`. -/
@[simp]
theorem curryConstLeft_zero_of_lt {k m : ℕ} (hkm : k < m)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    curryConstLeft hkm.le A 0 = 0 := by
  ext y
  rw [curryConstLeft_apply, _root_.zero_apply]
  have hpos : 0 < m - k := Nat.sub_pos_of_lt hkm
  let i₀ : Fin (m - k) := ⟨0, hpos⟩
  let j₀ : Fin m := Fin.cast (Nat.sub_add_cancel hkm.le) (Fin.castAdd k i₀)
  refine A.map_coord_zero j₀ ?_
  simp [j₀]

/-- Pairwise vanishing transfer: if `A w = 0` whenever two distinct coordinates of `w` satisfy a
binary relation `R`, then `curryConstLeft hkm A x y = 0` whenever two distinct coordinates of `y`
satisfy `R`. -/
theorem curryConstLeft_eq_zero_of_pair {k m : ℕ} (hkm : k ≤ m)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) {R : E → E → Prop}
    (hA : ∀ w : Fin m → E, (∃ i j : Fin m, i ≠ j ∧ R (w i) (w j)) → A w = 0)
    {y : Fin k → E} (hy : ∃ a b : Fin k, a ≠ b ∧ R (y a) (y b)) :
    curryConstLeft hkm A x y = 0 := by
  obtain ⟨a, b, hab, hR⟩ := hy
  rw [curryConstLeft_apply]
  refine hA _ ⟨Fin.cast (Nat.sub_add_cancel hkm) (Fin.natAdd (m - k) a),
    Fin.cast (Nat.sub_add_cancel hkm) (Fin.natAdd (m - k) b), ?_, ?_⟩
  · intro heq
    apply hab
    ext
    have hval := congrArg Fin.val heq
    simp only [Fin.val_cast, Fin.val_natAdd] at hval
    omega
  · simpa using hR

end CurryConstLeft

section IteratedFDerivDiag

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma iteratedFDeriv_diag_eq_comp {m : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (k : ℕ) (x : E) :
    iteratedFDeriv 𝕜 k (fun z ↦ A (fun _ ↦ z)) x =
      (A.iteratedFDeriv k (fun _ ↦ x)).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.pi fun _ : Fin m ↦ ContinuousLinearMap.id 𝕜 E := by
  let Δ : E →L[𝕜] (Fin m → E) :=
    ContinuousLinearMap.pi fun _ : Fin m ↦ ContinuousLinearMap.id 𝕜 E
  have hcomp : (fun z : E ↦ A (fun _ ↦ z)) = A ∘ Δ := rfl
  rw [hcomp, Δ.iteratedFDeriv_comp_right (A.contDiff (n := k)) x le_rfl, A.iteratedFDeriv_eq k]
  rfl

/-- For `m < k`, the `k`-th iterated Fréchet derivative of the diagonal `z ↦ A (z, …, z)` of any
continuous `m`-multilinear map `A` vanishes identically. -/
theorem iteratedFDeriv_diag_eq_zero_of_lt {m k : ℕ} (hmk : m < k)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) :
    iteratedFDeriv 𝕜 k (fun z ↦ A (fun _ ↦ z)) x = 0 := by
  have : IsEmpty (Fin k ↪ Fin m) :=
    ⟨fun e ↦ Nat.not_le_of_gt hmk (by simpa using Fintype.card_le_of_injective e e.injective)⟩
  rw [iteratedFDeriv_diag_eq_comp A k x]
  have hzero : A.iteratedFDeriv k (fun _ ↦ x) = 0 := by
    simp [_root_.ContinuousMultilinearMap.iteratedFDeriv]
  rw [hzero]
  ext
  simp

/-- For `k < m`, the `k`-th iterated Fréchet derivative of the diagonal `z ↦ A (z, …, z)` vanishes
at the origin `0 : E`. -/
theorem iteratedFDeriv_diag_zero_of_lt {k m : ℕ} (hkm : k < m)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    iteratedFDeriv 𝕜 k (fun z ↦ A (fun _ ↦ z)) 0 = 0 := by
  ext y
  rw [iteratedFDeriv_diag_eq_comp A k 0]
  simp only [_root_.ContinuousMultilinearMap.iteratedFDeriv, compContinuousLinearMap_apply,
    _root_.sum_apply, iteratedFDerivComponent_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.id_apply, Pi.compRightL_apply, _root_.zero_apply]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hnot_surj : ¬ Function.Surjective e := fun hsurj ↦
    hkm.ne (by simpa using Fintype.card_congr (Equiv.ofBijective e ⟨e.injective, hsurj⟩))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, ∀ i : Fin k, e i ≠ j₀ := by
    simpa [Function.Surjective] using hnot_surj
  have hj₀_mem : j₀ ∉ Set.range e := by simpa [Set.mem_range] using hj₀
  exact A.map_coord_zero j₀ (by simp [hj₀_mem])

/-- **Iterated Fréchet derivative of a symmetric multilinear diagonal**: if `A : E [×m]→L[𝕜] F` is
symmetric (`∀ σ, A.domDomCongr σ = A`) and `k ≤ m`, then at every `x : E`,
`iteratedFDeriv 𝕜 k (fun z ↦ A (fun _ ↦ z)) x = m.descFactorial k • curryConstLeft hkm A x`. -/
theorem iteratedFDeriv_diag_of_symm {k m : ℕ} (hkm : k ≤ m)
    {A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F}
    (hsym : ∀ σ : Equiv.Perm (Fin m), A.domDomCongr σ = A) (x : E) :
    iteratedFDeriv 𝕜 k (fun z ↦ A (fun _ ↦ z)) x =
      (Nat.descFactorial m k : 𝕜) • curryConstLeft hkm A x := by
  ext y
  rw [iteratedFDeriv_diag_eq_comp A k x, _root_.smul_apply]
  simp only [_root_.ContinuousMultilinearMap.iteratedFDeriv, compContinuousLinearMap_apply,
    _root_.sum_apply, iteratedFDerivComponent_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.id_apply, Pi.compRightL_apply]
  refine Eq.trans (b := ∑ _ : Fin k ↪ Fin m, curryConstLeft hkm A x y)
      (Finset.sum_congr rfl fun e _ ↦ ?_) ?_
  · classical
    have hcard_range : Fintype.card (Set.range e) = k := by
      simpa using (Fintype.card_congr e.toEquivRange).symm
    have hcard_compl : Fintype.card {j : Fin m // j ∉ Set.range e} = m - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_range]
    let eCompl : Fin (m - k) ≃ {j : Fin m // j ∉ Set.range e} :=
      (Fintype.equivFinOfCardEq hcard_compl).symm
    let τ : Fin ((m - k) + k) ≃ Fin m :=
      finSumFinEquiv.symm.trans
        ((Equiv.sumCongr eCompl e.toEquivRange).trans
          ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range e))))
    let σ : Equiv.Perm (Fin m) := (finCongr (Nat.sub_add_cancel hkm).symm).trans τ
    nth_rw 1 [← hsym σ]
    rw [domDomCongr_apply, curryConstLeft_apply]
    congr 1
    ext idx
    have hσ : σ idx = τ (Fin.cast (Nat.sub_add_cancel hkm).symm idx) := rfl
    rw [hσ, Function.comp_apply]
    generalize Fin.cast (Nat.sub_add_cancel hkm).symm idx = w
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) w
    · have hmem : (eCompl a : Fin m) ∉ Set.range e := (eCompl a).2
      have hτ : τ (Fin.castAdd k a) = (eCompl a : Fin m) := by simp [τ]
      simp [hτ, hmem]
    · have hτ : τ (Fin.natAdd (m - k) b) = e b := by simp [τ]
      rw [Fin.append_right]
      split_ifs with hm
      · exact congrArg y ((Equiv.symm_apply_eq _).2 (Subtype.ext hτ))
      · exact False.elim (hm (hτ ▸ Set.mem_range_self b))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]

end IteratedFDerivDiag

end ContinuousMultilinearMap

/-! ### Part 2: Smoothness and polynomial Fréchet derivatives of homogeneous polynomials -/

namespace ContinuousHomogeneousPoly

section PolyDerivBasic

variable {𝕜 E F G : Type*} {m : ℕ} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Every continuous `m`-homogeneous polynomial between normed spaces is `C^n` (including analytic
`n = ω`) for all `n : WithTop ℕ∞`. -/
theorem contDiff {n : WithTop ℕ∞} (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    ContDiff 𝕜 n P := by
  obtain ⟨A, hA⟩ := P.exists_multilinear
  have hP : (P : E → F) =
      A ∘ (ContinuousLinearMap.pi fun _ : Fin m ↦ ContinuousLinearMap.id 𝕜 E) :=
    funext hA
  rw [hP]
  exact A.contDiff.comp_continuousLinearMap

/-- Every continuous `m`-homogeneous polynomial between normed spaces is Fréchet differentiable. -/
theorem differentiable (P : ContinuousHomogeneousPoly 𝕜 m E F) : Differentiable 𝕜 P :=
  (contDiff P (n := 1)).differentiable one_ne_zero

/-- The `k`-th polynomial Fréchet derivative `\hat{d}^k P(x)` of a continuous `m`-homogeneous
polynomial `P : E → F` at `x : E`, defined as the continuous `k`-homogeneous polynomial induced on
the diagonal by `iteratedFDeriv 𝕜 k P x`. -/
def polyDeriv (k : ℕ) (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    ContinuousHomogeneousPoly 𝕜 k E F :=
  ofMultilinear (iteratedFDeriv 𝕜 k P x)

/-- Defining formula `polyDeriv k P x = ofMultilinear (iteratedFDeriv 𝕜 k P x)`. -/
theorem polyDeriv_def (k : ℕ) (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polyDeriv k P x = ofMultilinear (iteratedFDeriv 𝕜 k P x) :=
  (rfl)

@[simp, grind =]
theorem polyDeriv_apply (k : ℕ) (P : ContinuousHomogeneousPoly 𝕜 m E F) (x y : E) :
    polyDeriv k P x y = iteratedFDeriv 𝕜 k P x (fun _ ↦ y) := by
  rw [polyDeriv_def, ofMultilinear_apply]

/-- The `0`-th polynomial derivative of `P` at `x` is the constant polynomial with value `P x`. -/
theorem polyDeriv_zero_deg (P : ContinuousHomogeneousPoly 𝕜 m E F) (x y : E) :
    polyDeriv 0 P x y = P x := by
  rw [polyDeriv_apply, iteratedFDeriv_zero_apply]

/-- For `m < k`, the `k`-th iterated Fréchet derivative of a continuous `m`-homogeneous polynomial
vanishes identically. -/
theorem iteratedFDeriv_eq_zero_of_lt {k : ℕ} (hmk : m < k)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    iteratedFDeriv 𝕜 k P x = 0 := by
  obtain ⟨A, hA⟩ := P.exists_multilinear
  rw [show (P : E → F) = fun z ↦ A (fun _ ↦ z) from funext hA]
  exact PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_eq_zero_of_lt hmk A x

/-- For `m < k`, the `k`-th polynomial derivative `polyDeriv k P x` vanishes identically. -/
theorem polyDeriv_eq_zero_of_lt {k : ℕ} (hmk : m < k)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polyDeriv k P x = 0 := by
  ext y
  simp [polyDeriv_apply, iteratedFDeriv_eq_zero_of_lt hmk P x]

/-- For `k < m`, the `k`-th iterated Fréchet derivative of a continuous `m`-homogeneous polynomial
vanishes at the origin `0 : E`. -/
theorem iteratedFDeriv_zero_pt_of_lt {k : ℕ} (hkm : k < m)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    iteratedFDeriv 𝕜 k P 0 = 0 := by
  obtain ⟨A, hA⟩ := P.exists_multilinear
  rw [show (P : E → F) = fun z ↦ A (fun _ ↦ z) from funext hA]
  exact PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_zero_of_lt hkm A

/-- For `k < m`, the `k`-th polynomial derivative `polyDeriv k P 0` at the origin vanishes. -/
theorem polyDeriv_zero_pt_of_lt {k : ℕ} (hkm : k < m)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    polyDeriv k P 0 = 0 := by
  ext y
  simp [polyDeriv_apply, iteratedFDeriv_zero_pt_of_lt hkm P]

/-- At `k = m`, `polyDeriv m P x = m! • P` independently of the base point `x : E`. -/
theorem polyDeriv_self (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polyDeriv m P x = (m.factorial : 𝕜) • P := by
  obtain ⟨A, hA⟩ := P.exists_multilinear
  ext y
  rw [polyDeriv_apply, ContinuousHomogeneousPoly.smul_apply]
  have hPy : P y = A (fun _ ↦ y) := hA y
  rw [hPy, show (P : E → F) = fun z ↦ A (fun _ ↦ z) from funext hA]
  let Δ : E →L[𝕜] (Fin m → E) :=
    ContinuousLinearMap.pi fun _ : Fin m ↦ ContinuousLinearMap.id 𝕜 E
  have hcomp : (fun z : E ↦ A (fun _ ↦ z)) = A ∘ Δ := rfl
  rw [hcomp, Δ.iteratedFDeriv_comp_right (A.contDiff (n := m)) x le_rfl, A.iteratedFDeriv_eq m]
  simp only [_root_.ContinuousMultilinearMap.iteratedFDeriv,
    _root_.ContinuousMultilinearMap.compContinuousLinearMap_apply, _root_.sum_apply,
    _root_.ContinuousMultilinearMap.iteratedFDerivComponent_apply, Δ, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.id_apply, Pi.compRightL_apply]
  refine Eq.trans (b := ∑ _ : Fin m ↪ Fin m, A (fun _ ↦ y))
      (Finset.sum_congr rfl fun e _ ↦ ?_) ?_
  · congr 1; ext j
    have hsurj : Function.Surjective e := Finite.injective_iff_surjective.1 e.injective
    split_ifs with h
    · rfl
    · exact False.elim (h (hsurj j))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_self, Nat.cast_smul_eq_nsmul]

@[simp]
theorem polyDeriv_zero (k : ℕ) (x : E) :
    polyDeriv k (0 : ContinuousHomogeneousPoly 𝕜 m E F) x = 0 := by
  ext y
  rw [polyDeriv_apply, ContinuousHomogeneousPoly.zero_apply,
    show ((0 : ContinuousHomogeneousPoly 𝕜 m E F) : E → F) = 0 from
      funext ContinuousHomogeneousPoly.zero_apply,
    iteratedFDeriv_zero]
  simp

/-- Additivity of `polyDeriv` in the polynomial `P`. -/
theorem polyDeriv_add (k : ℕ) (P Q : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polyDeriv k (P + Q) x = polyDeriv k P x + polyDeriv k Q x := by
  ext y
  rw [polyDeriv_apply, ContinuousHomogeneousPoly.add_apply, polyDeriv_apply,
    polyDeriv_apply,
    show ((P + Q : ContinuousHomogeneousPoly 𝕜 m E F) : E → F) = (P : E → F) + (Q : E → F) from
      funext (ContinuousHomogeneousPoly.add_apply P Q),
    iteratedFDeriv_add_apply (contDiff P (n := k)).contDiffAt (contDiff Q (n := k)).contDiffAt,
    _root_.add_apply]

/-- Negation compatibility of `polyDeriv` in the polynomial `P`. -/
theorem polyDeriv_neg (k : ℕ) (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polyDeriv k (-P) x = -polyDeriv k P x := by
  ext y
  rw [polyDeriv_apply, ContinuousHomogeneousPoly.neg_apply, polyDeriv_apply,
    show ((-P : ContinuousHomogeneousPoly 𝕜 m E F) : E → F) = -(P : E → F) from
      funext (ContinuousHomogeneousPoly.neg_apply P),
    iteratedFDeriv_neg_apply, _root_.neg_apply]

/-- Subtraction compatibility of `polyDeriv` in the polynomial `P`. -/
theorem polyDeriv_sub (k : ℕ) (P Q : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polyDeriv k (P - Q) x = polyDeriv k P x - polyDeriv k Q x := by
  rw [sub_eq_add_neg, polyDeriv_add, polyDeriv_neg, ← sub_eq_add_neg]

/-- Scalar-multiplication compatibility of `polyDeriv` in the polynomial `P`. -/
theorem polyDeriv_smul (k : ℕ) (c : 𝕜) (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polyDeriv k (c • P) x = c • polyDeriv k P x := by
  ext y
  rw [polyDeriv_apply, ContinuousHomogeneousPoly.smul_apply, polyDeriv_apply,
    show ((c • P : ContinuousHomogeneousPoly 𝕜 m E F) : E → F) = c • (P : E → F) from
      funext (ContinuousHomogeneousPoly.smul_apply c P),
    iteratedFDeriv_const_smul_apply (contDiff P (n := k)).contDiffAt, _root_.smul_apply]

/-- Finite-sum linearity of `polyDeriv` in the polynomial family `f`. -/
theorem polyDeriv_sum {ι : Type*} (k : ℕ) (s : Finset ι)
    (f : ι → ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polyDeriv k (∑ i ∈ s, f i) x = ∑ i ∈ s, polyDeriv k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, polyDeriv_add, ih, Finset.sum_insert ha]

/-- Post-composition with a continuous linear map commutes with `polyDeriv`. -/
theorem polyDeriv_compCLM (k : ℕ) (L : F →L[𝕜] G) (P : ContinuousHomogeneousPoly 𝕜 m E F)
    (x : E) :
    polyDeriv k (compCLM L P) x = compCLM L (polyDeriv k P x) := by
  ext y
  rw [polyDeriv_apply, compCLM_apply, polyDeriv_apply,
    show ((compCLM L P : ContinuousHomogeneousPoly 𝕜 m E G) : E → G) = L ∘ P from
      funext (compCLM_apply L P),
    L.iteratedFDeriv_comp_left (contDiff P (n := k)).contDiffAt le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- **Monomial derivative formula**: for `k ≤ m`, `φ ∈ E*`, and `v ∈ F`,
`polyDeriv k (ofFunctional m φ v) x = (m.descFactorial k * (φ x) ^ (m - k)) • ofFunctional k φ v`.
-/
theorem polyDeriv_ofFunctional {k : ℕ} (hkm : k ≤ m) (φ : StrongDual 𝕜 E) (v : F) (x : E) :
    polyDeriv k (ofFunctional m φ v) x =
      ((Nat.descFactorial m k : 𝕜) * (φ x) ^ (m - k)) • ofFunctional k φ v := by
  let A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F :=
    ((_root_.ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜).compContinuousLinearMap
      fun _ ↦ φ).smulRight v
  have hsym (σ : Equiv.Perm (Fin m)) : A.domDomCongr σ = A := by
    ext w
    simp only [A, _root_.ContinuousMultilinearMap.domDomCongr_apply,
      _root_.ContinuousMultilinearMap.smulRight_apply,
      _root_.ContinuousMultilinearMap.compContinuousLinearMap_apply,
      _root_.ContinuousMultilinearMap.mkPiAlgebra_apply]
    rw [Equiv.prod_comp σ (fun i : Fin m ↦ φ (w i))]
  have hdiag : ((ofFunctional m φ v : ContinuousHomogeneousPoly 𝕜 m E F) : E → F) =
      fun z ↦ A (fun _ ↦ z) := by
    ext z
    simp [A, ofFunctional_apply, Finset.prod_const]
  ext y
  rw [polyDeriv_apply, hdiag,
    PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_of_symm hkm hsym x]
  simp only [_root_.smul_apply, PaperLib.ContinuousMultilinearMap.curryConstLeft_apply, A,
    _root_.ContinuousMultilinearMap.smulRight_apply,
    _root_.ContinuousMultilinearMap.compContinuousLinearMap_apply,
    _root_.ContinuousMultilinearMap.mkPiAlgebra_apply,
    ContinuousHomogeneousPoly.smul_apply, ofFunctional_apply]
  have hprod : (∏ i : Fin m, φ ((Fin.append (fun _ : Fin (m - k) ↦ x) (fun _ : Fin k ↦ y) ∘
      Fin.cast (Nat.sub_add_cancel hkm).symm) i)) = (φ x) ^ (m - k) * (φ y) ^ k := by
    rw [← (finCongr (Nat.sub_add_cancel hkm)).prod_comp]
    simp [Fin.prod_univ_add]
  rw [hprod, smul_smul, smul_smul, mul_assoc]

/-- **Codimension-one monomial derivative formula**: the `m`-th polynomial derivative of the
degree-`(m + 1)` monomial `x ↦ (φ x) ^ (m + 1) • v` at `x` equals
`((m + 1)! * φ x) • ofFunctional m φ v`. -/
theorem polyDeriv_pred_ofFunctional (m : ℕ) (φ : StrongDual 𝕜 E) (v : F) (x : E) :
    polyDeriv m (ofFunctional (m + 1) φ v) x =
      (((m + 1).factorial : 𝕜) * φ x) • ofFunctional m φ v := by
  have hm : m ≤ m + 1 := Nat.le_succ m
  have hsub : m + 1 - m = 1 := Nat.add_sub_cancel_left m 1
  have hdesc : Nat.descFactorial (m + 1) m = (m + 1).factorial := by
    rw [Nat.descFactorial_eq_div hm, hsub, Nat.factorial_one, Nat.div_one]
  rw [polyDeriv_ofFunctional hm φ v x, hdesc, hsub, pow_one]

end PolyDerivBasic

/-! ### Part 3: Symmetric polarization identities and norm bounds over `ℝ` and `ℂ` -/

section PolyDerivPolarize

variable {𝕜 E F : Type*} {m : ℕ} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Polarization formula for iterated Fréchet derivatives**: over `ℝ` or `ℂ`, for `k ≤ m`,
`iteratedFDeriv 𝕜 k P x = m.descFactorial k • curryConstLeft hkm (polarize P) x`. -/
theorem iteratedFDeriv_eq_descFactorial_smul_polarize {k : ℕ} (hkm : k ≤ m)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    iteratedFDeriv 𝕜 k P x =
      (Nat.descFactorial m k : 𝕜) •
        PaperLib.ContinuousMultilinearMap.curryConstLeft hkm (polarize P) x := by
  have hP : (P : E → F) = fun z ↦ polarize P (fun _ ↦ z) :=
    funext fun z ↦ (polarize_diag P z).symm
  rw [hP]
  exact PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_of_symm hkm
    (polarize_domDomCongr P) x

/-- **Factorial-quotient polarization formula for iterated Fréchet derivatives**: for `k ≤ m`,
`iteratedFDeriv 𝕜 k P x = (m! / (m - k)!) • curryConstLeft hkm (polarize P) x`. -/
theorem iteratedFDeriv_eq_factorial_div_smul_polarize {k : ℕ} (hkm : k ≤ m)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    iteratedFDeriv 𝕜 k P x =
      ((m.factorial / (m - k).factorial : ℕ) : 𝕜) •
        PaperLib.ContinuousMultilinearMap.curryConstLeft hkm (polarize P) x := by
  rw [iteratedFDeriv_eq_descFactorial_smul_polarize hkm P x, Nat.descFactorial_eq_div hkm]

/-- The symmetric polarization of `polyDeriv k P x` coincides with `iteratedFDeriv 𝕜 k P x` for
every degree `k : ℕ`. -/
theorem polarize_polyDeriv (P : ContinuousHomogeneousPoly 𝕜 m E F) (k : ℕ) (x : E) :
    polarize (polyDeriv k P x) = iteratedFDeriv 𝕜 k P x := by
  rcases le_or_gt k m with hkm | hmk
  · refine (polarize_unique (fun τ ↦ ?_) (fun y ↦ (polyDeriv_apply k P x y).symm)).symm
    rw [iteratedFDeriv_eq_descFactorial_smul_polarize hkm P x]
    ext y
    simp only [_root_.ContinuousMultilinearMap.domDomCongr_apply, _root_.smul_apply]
    congr 1
    exact DFunLike.congr_fun
      (PaperLib.ContinuousMultilinearMap.curryConstLeft_domDomCongr hkm
        (polarize_domDomCongr P) x τ) y
  · rw [polyDeriv_eq_zero_of_lt hmk P x, polarize_zero, iteratedFDeriv_eq_zero_of_lt hmk P x]

/-- Explicit polarization formula for `polyDeriv k P x` (`k ≤ m`) in terms of `Nat.descFactorial`.
-/
theorem polarize_polyDeriv_eq_descFactorial_smul {k : ℕ} (hkm : k ≤ m)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polarize (polyDeriv k P x) =
      (Nat.descFactorial m k : 𝕜) •
        PaperLib.ContinuousMultilinearMap.curryConstLeft hkm (polarize P) x := by
  rw [polarize_polyDeriv, iteratedFDeriv_eq_descFactorial_smul_polarize hkm P x]

/-- Explicit polarization formula for `polyDeriv k P x` (`k ≤ m`) using `m! / (m - k)!`. -/
theorem polarize_polyDeriv_eq_factorial_div_smul {k : ℕ} (hkm : k ≤ m)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polarize (polyDeriv k P x) =
      ((m.factorial / (m - k).factorial : ℕ) : 𝕜) •
        PaperLib.ContinuousMultilinearMap.curryConstLeft hkm (polarize P) x := by
  rw [polarize_polyDeriv, iteratedFDeriv_eq_factorial_div_smul_polarize hkm P x]

/-- Polynomial norm bound `‖polyDeriv k P x‖ ≤ m.descFactorial k * ‖polarize P‖ * ‖x‖ ^ (m - k)`
for `k ≤ m`. -/
theorem norm_polyDeriv_le {k : ℕ} (hkm : k ≤ m) (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    ‖polyDeriv k P x‖ ≤ (Nat.descFactorial m k : ℝ) * ‖polarize P‖ * ‖x‖ ^ (m - k) := by
  refine (norm_ofMultilinear_le (iteratedFDeriv 𝕜 k P x)).trans ?_
  rw [iteratedFDeriv_eq_descFactorial_smul_polarize hkm P x, norm_smul, RCLike.norm_natCast,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (PaperLib.ContinuousMultilinearMap.norm_curryConstLeft_le hkm (polarize P) x)
    (Nat.cast_nonneg _)

/-- Polynomial norm bound for `polyDeriv k P x` (`k ≤ m`) directly in terms of `‖P‖` via the
polarization inequality `‖polarize P‖ ≤ (m ^ m / m!) * ‖P‖`. -/
theorem norm_polyDeriv_le_polarConst {k : ℕ} (hkm : k ≤ m)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    ‖polyDeriv k P x‖ ≤
      (Nat.descFactorial m k : ℝ) * ((m : ℝ) ^ m / (m.factorial : ℝ)) * ‖P‖ * ‖x‖ ^ (m - k) := by
  refine (norm_polyDeriv_le hkm P x).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (norm_polarize_le P)
    (Nat.cast_nonneg (α := ℝ) (Nat.descFactorial m k))
  exact (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg x) (m - k)))

end PolyDerivPolarize

/-! ### Part 4: Concrete `[Nontrivial]` benchmark on `ℝ` -/

/-- **Concrete cubic benchmark on `ℝ`**: for the continuous `3`-homogeneous polynomial `P(z) = z^3`
on `ℝ` (`ofFunctional 3 (.id ℝ ℝ) 1`), its `2`-nd polynomial Fréchet derivative `\hat{d}^2 P(2)` at
`x = 2` evaluates at every `y : ℝ` to `(3! / 1!) * 2^1 * y^2 = 12 * y^2` and is nontrivial. -/
theorem polyDeriv_cubic_real_benchmark :
    (∀ y : ℝ,
      polyDeriv 2 (ofFunctional 3 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)) (2 : ℝ) y = 12 * y ^ 2) ∧
    polyDeriv 2 (ofFunctional 3 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)) (2 : ℝ) ≠ 0 := by
  have heval (y : ℝ) :
      polyDeriv 2 (ofFunctional 3 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)) (2 : ℝ) y = 12 * y ^ 2 := by
    rw [polyDeriv_ofFunctional (by decide : 2 ≤ 3)]
    simp only [ContinuousHomogeneousPoly.smul_apply, ofFunctional_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    norm_num [Nat.descFactorial]
  refine ⟨heval, fun h0 ↦ ?_⟩
  have h1 := heval 1
  rw [h0, ContinuousHomogeneousPoly.zero_apply] at h1
  norm_num at h1

end ContinuousHomogeneousPoly

end PaperLib
