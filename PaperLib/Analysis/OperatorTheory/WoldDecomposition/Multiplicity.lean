module

public import PaperLib.Analysis.Fourier.FejerRiesz.BlockCholesky
public import PaperLib.Analysis.GeneralizedFrame.Shift
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import PaperLib.Analysis.OperatorTheory.WoldDecomposition.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.Analysis.Normed.Lp.MapCLM

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Shift Multiplicity and Davidson's Cardinal Wold Decomposition

Cardinal multiplicity classification of unilateral shifts and arbitrary Hilbert-space isometries
over `[RCLike 𝕜]` via `ℓ²`-valued unitary equivalences and `HilbertBasis` cardinality invariance.

## Main declarations

* `PaperLib.lp.congrLeftLinearIsometryEquiv`, `PaperLib.lp.curryLinearIsometryEquiv`,
  `PaperLib.lp.swapLinearIsometryEquiv`, `PaperLib.lp.swapNatLinearIsometryEquiv`,
  `PaperLib.ContinuousLinearMap.lpCongr_single`,
  `PaperLib.ContinuousLinearMap.conj_lpCongr_mapCLM`,
  `PaperLib.ContinuousLinearMap.conj_lpCongr_ampliation`,
  `PaperLib.ContinuousLinearMap.conj_lpCongr_lpRightShift`: unitary equivalences on `ℓ²` spaces
  reindexing coordinates, currying/swapping product indices, and acting fiberwise, together with
  conjugation identities for `InnerProductSpace.lpRightShift`, `lp.mapCLM`, and `lp.ampliation`
  (`PaperLib.lp.conj_swapNat_lpRightShift`,
  `PaperLib.ContinuousLinearMap.conj_lpCongr_lpRightShift`).
* `PaperLib.HilbertBasis.cardinal_eq`, `PaperLib.HilbertBasis.mk_eq_mk`,
  `PaperLib.HilbertBasis.cardinal_eq_of_linearIsometryEquiv`,
  `PaperLib.HilbertBasis.mk_eq_mk_of_linearIsometryEquiv`: cardinal invariance of the index set
  of a `HilbertBasis` across arbitrary universes and linear isometric equivalences.
* `PaperLib.ContinuousLinearMap.isPureIsometry_iff_isUnilateralShift`,
  `PaperLib.ContinuousLinearMap.isPureIsometry_ampliation_lpRightShift`,
  `PaperLib.ContinuousLinearMap.isUnilateralShift_ampliation_lpRightShift`,
  `PaperLib.ContinuousLinearMap.wanderingSubspaceAmpliationLpRightShiftEquiv`,
  `PaperLib.ContinuousLinearMap.wanderingSubspaceHilbertBasisAmpliationLpRightShift`: equivalence
  of pure isometries and unilateral shifts on Hilbert spaces, and shift multiplicity of
  ampliated right shifts.
* `PaperLib.ContinuousLinearMap.mem_unitary_iff_woldWanderingSubspace_eq_bot`,
  `PaperLib.ContinuousLinearMap.isUnilateralShift_iff_woldUnitarySubspace_eq_bot`,
  `PaperLib.ContinuousLinearMap.exists_woldDecomposition_cardinal`,
  `PaperLib.ContinuousLinearMap.woldMultiplicity_eq_of_equiv`: characterizations of unitary and
  shift isometries, Davidson's cardinal Wold decomposition theorem, and uniqueness of the shift
  multiplicity cardinal and unitary equivalence class.

## References

* Béla Sz.-Nagy, Ciprian Foiaş, Hari Bercovici, and László Kérchy,
  *Harmonic Analysis of Operators on Hilbert Space*, 2nd ed., Springer, 2010,
  DOI `10.1007/978-1-4419-6094-8`.
* Paul S. Muhly and Baruch Solel, *Tensor Algebras, Induced Representations, and the Wold
  Decomposition*, Canadian Journal of Mathematics 51 (1999), no. 4, 850–880,
  DOI `10.4153/cjm-1999-037-8`.
* Zbigniew Burdak, Marek Kosiek, and Marek Słociński, *The canonical Wold decomposition of
  commuting isometries with finite dimensional wandering spaces*, Bulletin des Sciences
  Mathématiques 137 (2013), no. 5, 653–658 (online 2012),
  DOI `10.1016/j.bulsci.2012.12.007`.
-/

public section

noncomputable section

open Filter Topology
open scoped Cardinal ENNReal InnerProduct InnerProductSpace lp

universe u u₁ u₂

/-! ### Section 1: Reindexing, Currying, Swapping, and Fiberwise `ℓ²` Equivalences -/

namespace PaperLib.lp

open _root_.lp

section CongrLeft

variable {α β 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private lemma memℓp_comp_equiv {γ δ : Type*} (e : γ ≃ δ) (f : lp (fun _ : γ ↦ E) 2) :
    Memℓp (f ∘ e.symm) 2 :=
  memℓp_gen (((lp.memℓp f).summable two_toReal_pos).comp_injective e.symm.injective)

/-- Reindexing the domain of `lp (fun _ : α ↦ E) 2` along a bijection `e : α ≃ β` yields a
linear isometric equivalence `lp (fun _ : α ↦ E) 2 ≃ₗᵢ[𝕜] lp (fun _ : β ↦ E) 2`. -/
def congrLeftLinearIsometryEquiv (e : α ≃ β) :
    lp (fun _ : α ↦ E) 2 ≃ₗᵢ[𝕜] lp (fun _ : β ↦ E) 2 where
  toFun f := ⟨f ∘ e.symm, memℓp_comp_equiv e f⟩
  invFun g := ⟨g ∘ e, memℓp_comp_equiv e.symm g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := lp.ext <| funext fun a ↦ congrArg f (e.symm_apply_apply a)
  right_inv g := lp.ext <| funext fun b ↦ congrArg g (e.apply_symm_apply b)
  norm_map' f := by
    let g : lp (fun _ : β ↦ E) 2 := ⟨f ∘ e.symm, memℓp_comp_equiv e f⟩
    have hg : HasSum (fun j : β ↦ ‖g j‖ ^ (2 : ℝ≥0∞).toReal) (‖g‖ ^ (2 : ℝ≥0∞).toReal) :=
      lp.hasSum_norm two_toReal_pos g
    have hf : HasSum (fun j : β ↦ ‖f (e.symm j)‖ ^ (2 : ℝ≥0∞).toReal)
        (‖f‖ ^ (2 : ℝ≥0∞).toReal) :=
      (Equiv.hasSum_iff e.symm).mpr (lp.hasSum_norm two_toReal_pos f)
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) two_toReal_pos.ne').mp
      (hg.unique hf)

/-- Definitional coordinate formula for `lp.congrLeftLinearIsometryEquiv`. -/
theorem congrLeftLinearIsometryEquiv_def (e : α ≃ β) (f : lp (fun _ : α ↦ E) 2) :
    (congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e f : β → E) = f ∘ e.symm := (rfl)

/-- Pointwise evaluation of `lp.congrLeftLinearIsometryEquiv`. -/
@[simp, grind =]
theorem congrLeftLinearIsometryEquiv_apply (e : α ≃ β) (f : lp (fun _ : α ↦ E) 2) (j : β) :
    congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e f j = f (e.symm j) := (rfl)

/-- Pointwise evaluation of `(lp.congrLeftLinearIsometryEquiv e).symm`. -/
@[simp, grind =]
theorem congrLeftLinearIsometryEquiv_symm_apply (e : α ≃ β) (g : lp (fun _ : β ↦ E) 2) (i : α) :
    (congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e).symm g i = g (e i) := (rfl)

/-- `lp.congrLeftLinearIsometryEquiv` sends `lp.single 2 i x` to `lp.single 2 (e i) x`. -/
@[simp, grind =]
theorem congrLeftLinearIsometryEquiv_single [DecidableEq α] [DecidableEq β] (e : α ≃ β) (i : α)
    (x : E) :
    congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e (lp.single 2 i x) = lp.single 2 (e i) x := by
  ext j
  by_cases hj : j = e i
  · subst hj; simp
  · have hij : e.symm j ≠ i := fun h ↦ hj (by rw [← h, e.apply_symm_apply])
    simp [hj, hij]

/-- `(lp.congrLeftLinearIsometryEquiv e).symm` sends `lp.single 2 j x` to
`lp.single 2 (e.symm j) x`. -/
@[simp, grind =]
theorem congrLeftLinearIsometryEquiv_symm_single [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (j : β) (x : E) :
    (congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e).symm (lp.single 2 j x) =
      lp.single 2 (e.symm j) x := by
  ext i
  by_cases hi : i = e.symm j
  · subst hi; simp
  · have hji : e i ≠ j := fun h ↦ hi (by rw [← h, e.symm_apply_apply])
    simp [hi, hji]

/-- Conjugating a diagonal operator family `lp.mapCLM 2 T` by `congrLeftLinearIsometryEquiv e`
reindexes the family by `e.symm`. -/
theorem conj_congrLeft_mapCLM (e : α ≃ β) (T : α → (E →L[𝕜] E)) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) :
    (congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e :
        lp (fun _ : α ↦ E) 2 →L[𝕜] lp (fun _ : β ↦ E) 2) ∘L
      mapCLM 2 T hK hTK ∘L
      ((congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e).symm :
        lp (fun _ : β ↦ E) 2 →L[𝕜] lp (fun _ : α ↦ E) 2) =
      mapCLM 2 (T ∘ e.symm) hK (fun j ↦ hTK (e.symm j)) := by
  ext f j; simp

/-- Conjugating `lp.ampliation α 2 T` by `lp.congrLeftLinearIsometryEquiv e` yields
`lp.ampliation β 2 T`. -/
theorem conj_congrLeft_ampliation (e : α ≃ β) (T : E →L[𝕜] E) :
    (congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e :
        lp (fun _ : α ↦ E) 2 →L[𝕜] lp (fun _ : β ↦ E) 2) ∘L
      ampliation α 2 T ∘L
      ((congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) e).symm :
        lp (fun _ : β ↦ E) 2 →L[𝕜] lp (fun _ : α ↦ E) 2) =
      ampliation β 2 T := by
  ext f j; simp

end CongrLeft

section CurryAndSwap

variable {α β 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma summable_prod_of_lp (f : lp (fun _ : α × β ↦ E) 2) :
    (∀ a : α, Summable fun b : β ↦ ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal) ∧
      Summable fun a : α ↦ ∑' b : β, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
  (summable_prod_of_nonneg (fun p ↦ by positivity)).mp ((lp.memℓp f).summable two_toReal_pos)

private def curryFun (f : lp (fun _ : α × β ↦ E) 2) :
    lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2 := by
  refine ⟨fun a ↦ ⟨fun b ↦ f (a, b), memℓp_gen ((summable_prod_of_lp f).1 a)⟩, ?_⟩
  refine memℓp_gen ?_
  have hnorm (a : α) :
      ‖(⟨fun b ↦ f (a, b), memℓp_gen ((summable_prod_of_lp f).1 a)⟩ :
          lp (fun _ : β ↦ E) 2)‖ ^ (2 : ℝ≥0∞).toReal =
        ∑' b : β, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum two_toReal_pos _
  simp_rw [hnorm]
  exact (summable_prod_of_lp f).2

private lemma memℓp_uncurry (g : lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2) :
    Memℓp (fun p : α × β ↦ g p.1 p.2) 2 := by
  refine memℓp_gen ((summable_prod_of_nonneg (fun p ↦ by positivity)).mpr ?_)
  refine ⟨fun a ↦ (lp.memℓp (g a)).summable two_toReal_pos, ?_⟩
  have hnorm (a : α) :
      ∑' b : β, ‖g a b‖ ^ (2 : ℝ≥0∞).toReal = ‖g a‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.norm_rpow_eq_tsum two_toReal_pos (g a)).symm
  simp_rw [hnorm]
  exact (lp.memℓp g).summable two_toReal_pos

/-- Currying linear isometric equivalence identifying `lp (fun _ : α × β ↦ E) 2` with
`lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2`. -/
def curryLinearIsometryEquiv :
    lp (fun _ : α × β ↦ E) 2 ≃ₗᵢ[𝕜] lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2 where
  toFun := curryFun
  invFun g := ⟨fun p ↦ g p.1 p.2, memℓp_uncurry g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := lp.ext <| funext fun ⟨_, _⟩ ↦ rfl
  right_inv g := lp.ext <| funext fun _ ↦ lp.ext <| funext fun _ ↦ rfl
  norm_map' f := by
    have hL : ‖curryFun f‖ ^ (2 : ℝ≥0∞).toReal =
        ∑' a : α, ∑' b : β, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum two_toReal_pos]
      refine tsum_congr fun a ↦ lp.norm_rpow_eq_tsum two_toReal_pos _
    have hR : ‖f‖ ^ (2 : ℝ≥0∞).toReal =
        ∑' a : α, ∑' b : β, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum two_toReal_pos]
      exact ((lp.memℓp f).summable two_toReal_pos).tsum_prod' (summable_prod_of_lp f).1
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) two_toReal_pos.ne').mp
      (hL.trans hR.symm)

/-- Definitional coordinate formula for `lp.curryLinearIsometryEquiv`. -/
theorem curryLinearIsometryEquiv_def (f : lp (fun _ : α × β ↦ E) 2) (a : α) (b : β) :
    curryLinearIsometryEquiv (α := α) (β := β) (𝕜 := 𝕜) (E := E) f a b = f (a, b) := (rfl)

/-- Pointwise evaluation of `lp.curryLinearIsometryEquiv`. -/
@[simp, grind =]
theorem curryLinearIsometryEquiv_apply (f : lp (fun _ : α × β ↦ E) 2) (a : α) (b : β) :
    curryLinearIsometryEquiv (α := α) (β := β) (𝕜 := 𝕜) (E := E) f a b = f (a, b) := (rfl)

/-- Pointwise evaluation of `(lp.curryLinearIsometryEquiv).symm`. -/
@[simp, grind =]
theorem curryLinearIsometryEquiv_symm_apply (g : lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2)
    (p : α × β) :
    (curryLinearIsometryEquiv (α := α) (β := β) (𝕜 := 𝕜) (E := E)).symm g p = g p.1 p.2 := (rfl)

/-- Fubini swap equivalence `lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2 ≃ₗᵢ[𝕜]
lp (fun _ : β ↦ lp (fun _ : α ↦ E) 2) 2`. -/
def swapLinearIsometryEquiv :
    lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2 ≃ₗᵢ[𝕜]
      lp (fun _ : β ↦ lp (fun _ : α ↦ E) 2) 2 :=
  (curryLinearIsometryEquiv (α := α) (β := β) (𝕜 := 𝕜) (E := E)).symm.trans
    ((congrLeftLinearIsometryEquiv (𝕜 := 𝕜) (E := E) (Equiv.prodComm α β)).trans
      (curryLinearIsometryEquiv (α := β) (β := α) (𝕜 := 𝕜) (E := E)))

/-- Definitional coordinate formula for `lp.swapLinearIsometryEquiv`. -/
theorem swapLinearIsometryEquiv_def (f : lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2)
    (b : β) (a : α) :
    swapLinearIsometryEquiv (α := α) (β := β) (𝕜 := 𝕜) (E := E) f b a = f a b := (rfl)

/-- Pointwise evaluation of `lp.swapLinearIsometryEquiv`. -/
@[simp, grind =]
theorem swapLinearIsometryEquiv_apply (f : lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2)
    (b : β) (a : α) :
    swapLinearIsometryEquiv (α := α) (β := β) (𝕜 := 𝕜) (E := E) f b a = f a b := (rfl)

/-- Pointwise evaluation of `(lp.swapLinearIsometryEquiv).symm`. -/
@[simp, grind =]
theorem swapLinearIsometryEquiv_symm_apply (g : lp (fun _ : β ↦ lp (fun _ : α ↦ E) 2) 2)
    (a : α) (b : β) :
    (swapLinearIsometryEquiv (α := α) (β := β) (𝕜 := 𝕜) (E := E)).symm g a b = g b a := (rfl)

end CurryAndSwap

section SwapNat

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Canonical swap unitary equivalence identifying `lp (fun _ : ℕ ↦ lp (fun _ : ι ↦ 𝕜) 2) 2`
with `lp (fun _ : ι ↦ lp (fun _ : ℕ ↦ 𝕜) 2) 2`. -/
def swapNatLinearIsometryEquiv :
    lp (fun _ : ℕ ↦ lp (fun _ : ι ↦ 𝕜) 2) 2 ≃ₗᵢ[𝕜]
      lp (fun _ : ι ↦ lp (fun _ : ℕ ↦ 𝕜) 2) 2 :=
  swapLinearIsometryEquiv (α := ℕ) (β := ι) (𝕜 := 𝕜) (E := 𝕜)

/-- Definitional formula for `lp.swapNatLinearIsometryEquiv`. -/
theorem swapNatLinearIsometryEquiv_def :
    swapNatLinearIsometryEquiv (ι := ι) (𝕜 := 𝕜) =
      swapLinearIsometryEquiv (α := ℕ) (β := ι) (𝕜 := 𝕜) (E := 𝕜) := (rfl)

/-- Pointwise evaluation of `lp.swapNatLinearIsometryEquiv`. -/
@[simp, grind =]
theorem swapNatLinearIsometryEquiv_apply
    (f : lp (fun _ : ℕ ↦ lp (fun _ : ι ↦ 𝕜) 2) 2) (i : ι) (n : ℕ) :
    swapNatLinearIsometryEquiv (ι := ι) (𝕜 := 𝕜) f i n = f n i := (rfl)

/-- Pointwise evaluation of `(lp.swapNatLinearIsometryEquiv).symm`. -/
@[simp, grind =]
theorem swapNatLinearIsometryEquiv_symm_apply
    (g : lp (fun _ : ι ↦ lp (fun _ : ℕ ↦ 𝕜) 2) 2) (n : ℕ) (i : ι) :
    (swapNatLinearIsometryEquiv (ι := ι) (𝕜 := 𝕜)).symm g n i = g i n := (rfl)

/-- Conjugating `InnerProductSpace.lpRightShift` on `lp (fun _ : ℕ ↦ lp (fun _ : ι ↦ 𝕜) 2) 2`
by `lp.swapNatLinearIsometryEquiv` yields `lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)`.
-/
theorem conj_swapNat_lpRightShift :
    (swapNatLinearIsometryEquiv (ι := ι) (𝕜 := 𝕜) :
        lp (fun _ : ℕ ↦ lp (fun _ : ι ↦ 𝕜) 2) 2 →L[𝕜]
          lp (fun _ : ι ↦ lp (fun _ : ℕ ↦ 𝕜) 2) 2) ∘L
      InnerProductSpace.lpRightShift 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) ∘L
      ((swapNatLinearIsometryEquiv (ι := ι) (𝕜 := 𝕜)).symm :
        lp (fun _ : ι ↦ lp (fun _ : ℕ ↦ 𝕜) 2) 2 →L[𝕜]
          lp (fun _ : ℕ ↦ lp (fun _ : ι ↦ 𝕜) 2) 2) =
      ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜) := by
  ext g i n
  cases n <;> simp

end SwapNat

end PaperLib.lp

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section LpCongr

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]

/-- `ContinuousLinearMap.lpCongr e` sends `lp.single 2 i x` to `lp.single 2 i (e i x)`. -/
@[simp, grind =]
theorem lpCongr_single [DecidableEq ι] (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (i : ι) (x : E i) :
    lpCongr e (lp.single 2 i x) = lp.single 2 i (e i x) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Conjugating a direct-sum operator `lp.mapCLM 2 T` by `ContinuousLinearMap.lpCongr e`
conjugates each summand operator `T i` by `e i`. -/
theorem conj_lpCongr_mapCLM (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (T : ∀ i, E i →L[𝕜] E i)
    {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) :
    (lpCongr e : lp E 2 →L[𝕜] lp F 2) ∘L
      lp.mapCLM 2 T hK hTK ∘L
      ((lpCongr e).symm : lp F 2 →L[𝕜] lp E 2) =
      lp.mapCLM 2 (fun i ↦ (e i : E i →L[𝕜] F i) ∘L T i ∘L ((e i).symm : F i →L[𝕜] E i)) hK
        fun i ↦ by
          calc ‖(e i : E i →L[𝕜] F i) ∘L T i ∘L ((e i).symm : F i →L[𝕜] E i)‖
              ≤ ‖(e i : E i →L[𝕜] F i)‖ * ‖T i ∘L ((e i).symm : F i →L[𝕜] E i)‖ :=
                opNorm_comp_le _ _
            _ ≤ 1 * (‖T i‖ * ‖((e i).symm : F i →L[𝕜] E i)‖) := by
                gcongr
                · exact (e i).toLinearIsometry.norm_toContinuousLinearMap_le
                · exact opNorm_comp_le _ _
            _ ≤ 1 * (K * 1) := by
                gcongr
                · exact hTK i
                · exact (e i).symm.toLinearIsometry.norm_toContinuousLinearMap_le
            _ = K := by ring := by
  ext g i; simp

/-- Conjugating `lp.ampliation ι 2 T` by `ContinuousLinearMap.lpCongr (fun _ ↦ e)` yields the
ampliation of the conjugated operator. -/
theorem conj_lpCongr_ampliation {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    (e : X ≃ₗᵢ[𝕜] Y) (T : X →L[𝕜] X) :
    (lpCongr (fun _ : ι ↦ e) :
        lp (fun _ : ι ↦ X) 2 →L[𝕜] lp (fun _ : ι ↦ Y) 2) ∘L
      lp.ampliation ι 2 T ∘L
      ((lpCongr (fun _ : ι ↦ e)).symm :
        lp (fun _ : ι ↦ Y) 2 →L[𝕜] lp (fun _ : ι ↦ X) 2) =
      lp.ampliation ι 2 ((e : X →L[𝕜] Y) ∘L T ∘L (e.symm : Y →L[𝕜] X)) := by
  ext g i; simp

/-- Conjugating `InnerProductSpace.lpRightShift 𝕜 X` by `ContinuousLinearMap.lpCongr (fun _ ↦ e)`
for a linear isometric equivalence `e : X ≃ₗᵢ[𝕜] Y` yields `InnerProductSpace.lpRightShift 𝕜 Y`. -/
theorem conj_lpCongr_lpRightShift {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    (e : X ≃ₗᵢ[𝕜] Y) :
    (lpCongr (fun _ : ℕ ↦ e) :
        lp (fun _ : ℕ ↦ X) 2 →L[𝕜] lp (fun _ : ℕ ↦ Y) 2) ∘L
      InnerProductSpace.lpRightShift 𝕜 X ∘L
      ((lpCongr (fun _ : ℕ ↦ e)).symm :
        lp (fun _ : ℕ ↦ Y) 2 →L[𝕜] lp (fun _ : ℕ ↦ X) 2) =
      InnerProductSpace.lpRightShift 𝕜 Y := by
  ext g (_ | n) <;> simp

end LpCongr

end PaperLib.ContinuousLinearMap

/-! ### Section 2: Cardinal Invariance of `HilbertBasis` -/

namespace PaperLib.HilbertBasis

section CardinalInvariance

private lemma cardinal_le_aux {ι₁ : Type u₁} {ι₂ : Type u₂} {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 E) :
    Cardinal.lift.{u₁} #ι₂ ≤ Cardinal.lift.{u₂} #ι₁ := by
  rcases finite_or_infinite ι₁ with hfin | hinf
  · have : Fintype ι₁ := Fintype.ofFinite ι₁
    let B₁ : Module.Basis ι₁ 𝕜 E := (b₁.toOrthonormalBasis).toBasis
    have : Module.Finite 𝕜 E := Module.Finite.of_basis B₁
    have hcard : #ι₂ ≤ (Module.finrank 𝕜 E : Cardinal.{u₂}) :=
      b₂.orthonormal.linearIndependent.cardinalMk_le_finrank
    rw [Module.finrank_eq_card_basis B₁] at hcard
    have hlift := Cardinal.lift_le.{u₁}.mpr hcard
    simpa [Cardinal.mk_fintype] using hlift
  · let S : ι₁ → Set ι₂ := fun i ↦ {j : ι₂ | ⟪b₂ j, b₁ i⟫_𝕜 ≠ 0}
    have hS_cnt : ∀ i : ι₁, (S i).Countable := fun i ↦ by
      have hsum : Summable fun j : ι₂ ↦ ‖b₂.repr (b₁ i) j‖ ^ (2 : ℝ≥0∞).toReal :=
        (lp.memℓp (b₂.repr (b₁ i))).summable (by norm_num)
      have hsupp := hsum.countable_support
      have heq : S i = Function.support fun j : ι₂ ↦ ‖b₂.repr (b₁ i) j‖ ^ (2 : ℝ≥0∞).toReal := by
        ext j
        simp [S, Function.mem_support, b₂.repr_apply_apply]
      rwa [heq]
    have hcov : (⋃ i : ι₁, S i) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro j
      by_contra hj
      simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, not_exists, not_not] at hj
      have hzero : b₁.repr (b₂ j) = 0 := lp.ext <| funext fun i ↦ by
        rw [b₁.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, ← inner_conj_symm, hj i, map_zero]
      exact b₂.orthonormal.ne_zero j (b₁.repr.injective (by simpa using hzero))
    have hS_le : ∀ i : ι₁, Cardinal.lift.{u₁} #(S i) ≤ Cardinal.lift.{u₁} ℵ₀ := fun i ↦
      Cardinal.lift_le.mpr (Cardinal.le_aleph0_iff_set_countable.mpr (hS_cnt i))
    have hsup : (⨆ i : ι₁, Cardinal.lift.{u₁} #(S i)) ≤ Cardinal.lift.{u₁} ℵ₀ :=
      ciSup_le' hS_le
    calc Cardinal.lift.{u₁} #ι₂
        = Cardinal.lift.{u₁} #(Set.univ : Set ι₂) := by simp
      _ = Cardinal.lift.{u₁} #(⋃ i : ι₁, S i) := by rw [hcov]
      _ ≤ Cardinal.lift.{u₂} #ι₁ * ⨆ i : ι₁, Cardinal.lift.{u₁} #(S i) :=
          Cardinal.mk_iUnion_le_lift S
      _ ≤ Cardinal.lift.{u₂} #ι₁ * Cardinal.lift.{u₁} ℵ₀ := by gcongr
      _ = Cardinal.lift.{u₂} #ι₁ * ℵ₀ := by simp
      _ = Cardinal.lift.{u₂} (#ι₁ * ℵ₀) := by simp
      _ = Cardinal.lift.{u₂} #ι₁ := by rw [Cardinal.mk_mul_aleph0_eq]

/-- **Cardinal invariance of Hilbert bases.** Any two `HilbertBasis` families of the same inner
product space `E` have the same cardinality up to universe lifting. -/
theorem cardinal_eq {ι₁ : Type u₁} {ι₂ : Type u₂} {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 E) :
    Cardinal.lift.{u₂} #ι₁ = Cardinal.lift.{u₁} #ι₂ :=
  le_antisymm (cardinal_le_aux b₂ b₁) (cardinal_le_aux b₁ b₂)

/-- Same-universe specialization of `PaperLib.HilbertBasis.cardinal_eq`: any two `HilbertBasis`
families in the same universe `u` of the same inner product space have equal cardinality. -/
theorem mk_eq_mk {ι₁ ι₂ : Type u} {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 E) :
    #ι₁ = #ι₂ :=
  Cardinal.lift_inj.mp (cardinal_eq b₁ b₂)

/-- Transported cardinal invariance: if `e : E ≃ₗᵢ[𝕜] F` is a linear isometric equivalence, then
any `HilbertBasis` of `E` and any `HilbertBasis` of `F` have the same cardinality up to lifting.
-/
theorem cardinal_eq_of_linearIsometryEquiv {ι₁ : Type u₁} {ι₂ : Type u₂} {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F) :
    Cardinal.lift.{u₂} #ι₁ = Cardinal.lift.{u₁} #ι₂ :=
  cardinal_eq (b₁.mapₗᵢ e) b₂

/-- Same-universe cardinal invariance across a linear isometric equivalence `e : E ≃ₗᵢ[𝕜] F`. -/
theorem mk_eq_mk_of_linearIsometryEquiv {ι₁ ι₂ : Type u} {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F) :
    #ι₁ = #ι₂ :=
  Cardinal.lift_inj.mp (cardinal_eq_of_linearIsometryEquiv e b₁ b₂)

end CardinalInvariance

end PaperLib.HilbertBasis

/-! ### Section 3: Pure Isometries, Unilateral Shifts, and Ampliated Right Shifts -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section ShiftEquivalence

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `PaperLib.ContinuousLinearMap.wanderingSubspace` coincides definitionally with
`PaperLib.ContinuousLinearMap.woldWanderingSubspace`. -/
theorem wanderingSubspace_eq_woldWanderingSubspace (T : H →L[𝕜] H) :
    wanderingSubspace T = woldWanderingSubspace T := (rfl)

/-- `PaperLib.ContinuousLinearMap.IsPureIsometry` holds if and only if `T` is an isometry with
`woldUnitarySubspace T = ⊥`. -/
theorem isPureIsometry_iff_woldUnitarySubspace_eq_bot (T : H →L[𝕜] H) :
    IsPureIsometry T ↔ Isometry T ∧ woldUnitarySubspace T = ⊥ := Iff.rfl

/-- On a complete Hilbert space, every unilateral shift is a pure isometry. -/
theorem IsUnilateralShift.isPureIsometry [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsUnilateralShift T) : IsPureIsometry T := by
  refine ⟨hT.isometry, eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot 𝕜).mpr ?_⟩
  have hnorm := norm_adjoint_pow_eq_of_mem_woldUnitarySubspace hT.isometry hx
  exact norm_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (hnorm n).symm)
    (by simpa only [norm_zero] using (hT.tendsto_adjoint_pow_zero x).norm))

/-- On a complete Hilbert space, every pure isometry is a unilateral shift. -/
theorem IsPureIsometry.isUnilateralShift [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsPureIsometry T) : IsUnilateralShift T :=
  (isUnilateralShift_iff_tendsto_adjoint_pow_zero hT.isometry).mpr fun x ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (hT.tendsto_norm_adjoint_pow x)

/-- On a complete Hilbert space, a bounded operator is a pure isometry if and only if it is a
unilateral shift. -/
theorem isPureIsometry_iff_isUnilateralShift [CompleteSpace H] {T : H →L[𝕜] H} :
    IsPureIsometry T ↔ IsUnilateralShift T :=
  ⟨IsPureIsometry.isUnilateralShift, IsUnilateralShift.isPureIsometry⟩

private lemma conj_pow_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) (n : ℕ) :
    (((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) ^ n) =
      (e : E →L[𝕜] F) ∘L (T ^ n) ∘L (e.symm : F →L[𝕜] E) := by
  induction n with
  | zero => ext y; simp
  | succ n ih => rw [pow_succ', pow_succ', mul_def, mul_def, ih]; ext y; simp

/-- Pure isometries are preserved under conjugation by a linear isometric equivalence. -/
theorem IsPureIsometry.conj_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {T : E →L[𝕜] E} (hT : IsPureIsometry T) (e : E ≃ₗᵢ[𝕜] F) :
    IsPureIsometry ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) := by
  refine ⟨e.isometry.comp (hT.isometry.comp e.symm.isometry), eq_bot_iff.mpr fun y hy ↦ ?_⟩
  rw [Submodule.mem_bot]
  have hemem : e.symm y ∈ ⨅ n : ℕ, LinearMap.range ((T ^ n).toLinearMap) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨z, hz⟩ := (Submodule.mem_iInf _).mp hy n
    have hz' : ((e : E →L[𝕜] F) ∘L (T ^ n) ∘L (e.symm : F →L[𝕜] E)) z = y := by
      rw [← conj_pow_linearIsometryEquiv]; exact hz
    refine ⟨e.symm z, e.injective ?_⟩
    rw [e.apply_symm_apply]
    exact hz'
  rw [hT.iInf_range_pow_eq_bot, Submodule.mem_bot] at hemem
  exact e.symm.injective (by simpa using hemem)

/-- Unilateral shifts on complete Hilbert spaces are preserved under conjugation by a linear
isometric equivalence. -/
theorem IsUnilateralShift.conj_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] E} (hT : IsUnilateralShift T) (e : E ≃ₗᵢ[𝕜] F) :
    IsUnilateralShift ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) :=
  IsPureIsometry.isUnilateralShift (IsPureIsometry.conj_linearIsometryEquiv hT.isPureIsometry e)

end ShiftEquivalence

section AmpliationShift

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- The ampliated right shift `lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)` is a
pure isometry for any index type `ι`. -/
theorem isPureIsometry_ampliation_lpRightShift :
    IsPureIsometry (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)) := by
  rw [← PaperLib.lp.conj_swapNat_lpRightShift (ι := ι) (𝕜 := 𝕜)]
  exact IsPureIsometry.conj_linearIsometryEquiv
    (isPureIsometry_lpRightShift 𝕜 (_root_.lp (fun _ : ι ↦ 𝕜) 2))
    PaperLib.lp.swapNatLinearIsometryEquiv

/-- The ampliated right shift `lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)` is a
unilateral shift for any index type `ι`. -/
theorem isUnilateralShift_ampliation_lpRightShift :
    IsUnilateralShift (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)) :=
  IsPureIsometry.isUnilateralShift isPureIsometry_ampliation_lpRightShift

/-- Membership characterization of the canonical wandering subspace of the ampliated right shift
`lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)`. -/
@[grind =]
theorem mem_woldWanderingSubspace_ampliation_lpRightShift_iff
    {f : _root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2} :
    f ∈ woldWanderingSubspace (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)) ↔
      ∀ i : ι, f i = _root_.lp.single 2 0 (f i 0) := by
  rw [woldWanderingSubspace_eq_ker_adjoint, _root_.lp.adjoint_ampliation,
    InnerProductSpace.adjoint_lpRightShift, LinearMap.mem_ker, coe_coe]
  constructor
  · intro hf i
    rw [← InnerProductSpace.mem_ker_lpLeftShift_iff_eq_single (𝕜 := 𝕜) (E := 𝕜),
      LinearMap.mem_ker, coe_coe]
    have hfi := congrArg (fun g : _root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 ↦ g i) hf
    simpa using hfi
  · intro hf
    ext i n
    have hfi : InnerProductSpace.lpLeftShift 𝕜 𝕜 (f i) = 0 := by
      rw [← coe_coe, ← LinearMap.mem_ker, InnerProductSpace.mem_ker_lpLeftShift_iff_eq_single]
      exact hf i
    have hfin := congrArg (fun g : _root_.lp (fun _ : ℕ ↦ 𝕜) 2 ↦ g n) hfi
    simpa using hfin

private lemma memℓp_eval_zero_of_mem_wandering
    (f : ↥(woldWanderingSubspace
      (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)))) :
    Memℓp (fun i : ι ↦ f.1 i 0) 2 := by
  refine memℓp_gen ?_
  have hnorm (i : ι) : ‖f.1 i 0‖ ^ (2 : ℝ≥0∞).toReal = ‖f.1 i‖ ^ (2 : ℝ≥0∞).toReal := by
    have hfi := mem_woldWanderingSubspace_ampliation_lpRightShift_iff.mp f.2 i
    conv_rhs => rw [hfi, _root_.lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  simp_rw [hnorm]
  exact (_root_.lp.memℓp f.1).summable (by norm_num)

private lemma memℓp_single_zero (g : _root_.lp (fun _ : ι ↦ 𝕜) 2) :
    Memℓp (fun i : ι ↦ _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (g i)) 2 := by
  refine memℓp_gen ?_
  have hnorm (i : ι) :
      ‖_root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (g i)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖g i‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [_root_.lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  simp_rw [hnorm]
  exact (_root_.lp.memℓp g).summable (by norm_num)

/-- Canonical linear isometric equivalence between the wandering subspace of
`lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)` and `lp (fun _ : ι ↦ 𝕜) 2`. -/
def wanderingSubspaceAmpliationLpRightShiftEquiv :
    ↥(woldWanderingSubspace (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜))) ≃ₗᵢ[𝕜]
      _root_.lp (fun _ : ι ↦ 𝕜) 2 where
  toFun f := ⟨fun i ↦ f.1 i 0, memℓp_eval_zero_of_mem_wandering f⟩
  invFun g :=
    ⟨⟨fun i ↦ _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (g i), memℓp_single_zero g⟩,
      mem_woldWanderingSubspace_ampliation_lpRightShift_iff.mpr fun i ↦ by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| _root_.lp.ext <| funext fun i ↦
    (mem_woldWanderingSubspace_ampliation_lpRightShift_iff.mp f.2 i).symm
  right_inv g := _root_.lp.ext <| funext fun i ↦ by simp
  norm_map' f := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    let out : _root_.lp (fun _ : ι ↦ 𝕜) 2 := ⟨fun i ↦ f.1 i 0, memℓp_eval_zero_of_mem_wandering f⟩
    have hL : ‖out‖ ^ (2 : ℝ≥0∞).toReal = ∑' i : ι, ‖f.1 i 0‖ ^ (2 : ℝ≥0∞).toReal :=
      _root_.lp.norm_rpow_eq_tsum hp out
    have hR : ‖f‖ ^ (2 : ℝ≥0∞).toReal = ∑' i : ι, ‖f.1 i‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [← Submodule.norm_coe f]
      exact _root_.lp.norm_rpow_eq_tsum hp f.1
    have hterm (i : ι) : ‖f.1 i 0‖ ^ (2 : ℝ≥0∞).toReal = ‖f.1 i‖ ^ (2 : ℝ≥0∞).toReal := by
      have hfi := mem_woldWanderingSubspace_ampliation_lpRightShift_iff.mp f.2 i
      conv_rhs => rw [hfi, _root_.lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    simp_rw [hterm] at hL
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp (hL.trans hR.symm)

/-- Definitional formula for
`PaperLib.ContinuousLinearMap.wanderingSubspaceAmpliationLpRightShiftEquiv`. -/
theorem wanderingSubspaceAmpliationLpRightShiftEquiv_def
    (f : ↥(woldWanderingSubspace
      (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜))))
    (i : ι) :
    wanderingSubspaceAmpliationLpRightShiftEquiv f i = f.1 i 0 := (rfl)

/-- Coordinate evaluation of
`PaperLib.ContinuousLinearMap.wanderingSubspaceAmpliationLpRightShiftEquiv`. -/
@[simp, grind =]
theorem wanderingSubspaceAmpliationLpRightShiftEquiv_apply
    (f : ↥(woldWanderingSubspace
      (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜))))
    (i : ι) :
    wanderingSubspaceAmpliationLpRightShiftEquiv f i = f.1 i 0 := (rfl)

/-- Coordinate evaluation of the inverse of `wanderingSubspaceAmpliationLpRightShiftEquiv`. -/
@[simp, grind =]
theorem wanderingSubspaceAmpliationLpRightShiftEquiv_symm_apply
    (g : _root_.lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    ((wanderingSubspaceAmpliationLpRightShiftEquiv (ι := ι) (𝕜 := 𝕜)).symm g).1 i =
      _root_.lp.single 2 0 (g i) := (rfl)

end AmpliationShift

section AmpliationBasis

/-- Canonical `HilbertBasis` of `woldWanderingSubspace (lp.ampliation ι 2
(InnerProductSpace.lpRightShift 𝕜 𝕜))` indexed by `ι`. -/
def wanderingSubspaceHilbertBasisAmpliationLpRightShift (ι 𝕜 : Type*) [RCLike 𝕜] :
    _root_.HilbertBasis ι 𝕜
      ↥(woldWanderingSubspace (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜))) :=
  _root_.HilbertBasis.ofRepr wanderingSubspaceAmpliationLpRightShiftEquiv

/-- Definitional equation for `wanderingSubspaceHilbertBasisAmpliationLpRightShift`. -/
theorem wanderingSubspaceHilbertBasisAmpliationLpRightShift_def (ι 𝕜 : Type*) [RCLike 𝕜] :
    (wanderingSubspaceHilbertBasisAmpliationLpRightShift ι 𝕜).repr =
      wanderingSubspaceAmpliationLpRightShiftEquiv := (rfl)

/-- Evaluation of `wanderingSubspaceHilbertBasisAmpliationLpRightShift` at index `i`. -/
@[simp, grind =]
theorem wanderingSubspaceHilbertBasisAmpliationLpRightShift_apply {ι 𝕜 : Type*} [RCLike 𝕜]
    [DecidableEq ι] (i : ι) :
    (wanderingSubspaceHilbertBasisAmpliationLpRightShift ι 𝕜 i).1 =
      _root_.lp.single 2 i (_root_.lp.single 2 (0 : ℕ) (1 : 𝕜)) := by
  rw [← _root_.HilbertBasis.repr_symm_single
    (wanderingSubspaceHilbertBasisAmpliationLpRightShift ι 𝕜) i]
  have hsymm :
      (wanderingSubspaceHilbertBasisAmpliationLpRightShift ι 𝕜).repr.symm =
        wanderingSubspaceAmpliationLpRightShiftEquiv.symm := (rfl)
  ext j n
  rw [congrArg (fun e ↦ (e (_root_.lp.single 2 i 1)).1 j n) hsymm,
    wanderingSubspaceAmpliationLpRightShiftEquiv_symm_apply]
  by_cases hj : j = i
  · subst hj; simp [_root_.lp.single_apply]
  · simp [_root_.lp.single_apply, hj]

end AmpliationBasis

/-! ### Section 4: Characterizations, Davidson's Wold Theorem, and Multiplicity Uniqueness -/

section Characterizations

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- An operator `W : H →L[𝕜] H` on a Hilbert space is unitary if and only if it is an isometry
with trivial wandering subspace `woldWanderingSubspace W = ⊥`. -/
theorem mem_unitary_iff_isometry_and_woldWanderingSubspace_eq_bot {W : H →L[𝕜] H} :
    W ∈ unitary (H →L[𝕜] H) ↔ Isometry W ∧ woldWanderingSubspace W = ⊥ := by
  constructor
  · intro hW
    have hiso : Isometry W := (Unitary.linearIsometryEquiv ⟨W, hW⟩).isometry
    have hsurj : Function.Surjective W := (Unitary.linearIsometryEquiv ⟨W, hW⟩).surjective
    have htop : LinearMap.range (W : H →ₗ[𝕜] H) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    refine ⟨hiso, ?_⟩
    rw [woldWanderingSubspace_def, htop, Submodule.top_orthogonal_eq_bot]
  · rintro ⟨hiso, hwand⟩
    have hclosed : IsClosed (LinearMap.range (W : H →ₗ[𝕜] H) : Set H) := by
      rw [LinearMap.coe_range]
      exact hiso.isClosedEmbedding.isClosed_range
    have : CompleteSpace (LinearMap.range (W : H →ₗ[𝕜] H)) := hclosed.completeSpace_coe
    have htop : LinearMap.range (W : H →ₗ[𝕜] H) = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp (by simpa [woldWanderingSubspace_def] using hwand)
    have hsurj : Function.Surjective W := LinearMap.range_eq_top.mp htop
    let e : H ≃ₗᵢ[𝕜] H := LinearIsometryEquiv.ofSurjective
      { toLinearMap := (W : H →ₗ[𝕜] H)
        norm_map' := hiso.norm_map_of_map_zero (map_zero W) } hsurj
    have he : (e : H →L[𝕜] H) = W := by ext x; rfl
    rw [← he, ← Unitary.coe_symm_linearIsometryEquiv_apply e]
    exact (Unitary.linearIsometryEquiv.symm e).property

/-- An isometry `W : H →L[𝕜] H` on a Hilbert space is unitary if and only if
`woldWanderingSubspace W = ⊥`. -/
theorem mem_unitary_iff_woldWanderingSubspace_eq_bot {W : H →L[𝕜] H} (hW : Isometry W) :
    W ∈ unitary (H →L[𝕜] H) ↔ woldWanderingSubspace W = ⊥ := by
  rw [mem_unitary_iff_isometry_and_woldWanderingSubspace_eq_bot]
  exact and_iff_right hW

/-- An isometry `W : H →L[𝕜] H` on a Hilbert space is unitary if and only if
`woldShiftSubspace W = ⊥`. -/
theorem mem_unitary_iff_woldShiftSubspace_eq_bot {W : H →L[𝕜] H} (hW : Isometry W) :
    W ∈ unitary (H →L[𝕜] H) ↔ woldShiftSubspace W = ⊥ := by
  rw [mem_unitary_iff_woldWanderingSubspace_eq_bot hW]
  refine ⟨fun h ↦ by rw [woldShiftSubspace_def, h]; simp, fun h ↦ ?_⟩
  have hle : woldWanderingSubspace W ≤ woldShiftSubspace W := fun x hx ↦
    Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 (by simpa using hx))
  rw [h] at hle
  exact le_bot_iff.mp hle

/-- A bounded operator `W : H →L[𝕜] H` on a Hilbert space is a unilateral shift if and only if it
is an isometry with `woldUnitarySubspace W = ⊥`. -/
theorem isUnilateralShift_iff_isometry_and_woldUnitarySubspace_eq_bot {W : H →L[𝕜] H} :
    IsUnilateralShift W ↔ Isometry W ∧ woldUnitarySubspace W = ⊥ := by
  rw [← isPureIsometry_iff_isUnilateralShift, isPureIsometry_iff_woldUnitarySubspace_eq_bot]

/-- An isometry `W : H →L[𝕜] H` on a Hilbert space is a unilateral shift if and only if
`woldUnitarySubspace W = ⊥`. -/
theorem isUnilateralShift_iff_woldUnitarySubspace_eq_bot {W : H →L[𝕜] H} (hW : Isometry W) :
    IsUnilateralShift W ↔ woldUnitarySubspace W = ⊥ := by
  rw [isUnilateralShift_iff_isometry_and_woldUnitarySubspace_eq_bot]
  exact and_iff_right hW

/-- An isometry `W : H →L[𝕜] H` on a Hilbert space is a unilateral shift if and only if
`woldShiftSubspace W = ⊤`. -/
theorem isUnilateralShift_iff_woldShiftSubspace_eq_top {W : H →L[𝕜] H} (hW : Isometry W) :
    IsUnilateralShift W ↔ woldShiftSubspace W = ⊤ := by
  rw [isUnilateralShift_iff_woldUnitarySubspace_eq_bot hW,
    ← orthogonal_woldShiftSubspace_eq_woldUnitarySubspace hW, Submodule.orthogonal_eq_bot_iff]

end Characterizations

section DavidsonWold

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma woldWanderingSubspace_le_woldShiftSubspace (W : H →L[𝕜] H) :
    woldWanderingSubspace W ≤ woldShiftSubspace W := fun x hx ↦
  Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 (by simpa using hx))

private lemma mem_restrict_woldShiftSubspace_wandering_iff {W : H →L[𝕜] H} (hW : Isometry W)
    (x : ↥(woldShiftSubspace W)) :
    x ∈ wanderingSubspace (W.restrict (woldShiftSubspace_mapsTo W)) ↔
      (x : H) ∈ woldWanderingSubspace W := by
  rw [mem_wanderingSubspace_iff, woldWanderingSubspace_def, Submodule.mem_orthogonal]
  refine ⟨fun hx y hy ↦ ?_, fun hx y ↦ hx (W (y : H)) ⟨y, rfl⟩⟩
  obtain ⟨z, rfl⟩ := hy
  have hsup : woldUnitarySubspace W ⊔ woldShiftSubspace W = ⊤ :=
    sup_woldUnitarySubspace_woldShiftSubspace_eq_top hW
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ (Submodule.mem_top : z ∈ _))
  have horth : ⟪W u, (x : H)⟫_𝕜 = 0 :=
    (isOrtho_woldUnitarySubspace_woldShiftSubspace hW).inner_eq
      (woldUnitarySubspace_mapsTo W u hu) x.2
  have hv0 : ⟪W v, (x : H)⟫_𝕜 = 0 := hx ⟨v, hv⟩
  change ⟪W (u + v), (x : H)⟫_𝕜 = 0
  rw [map_add, inner_add_left, horth, hv0, zero_add]

/-- Canonical linear isometric equivalence identifying the wandering subspace of the shift
restriction `W.restrict (woldShiftSubspace_mapsTo W)` with `woldWanderingSubspace W`. -/
def restrictWoldShiftSubspaceWanderingEquiv {W : H →L[𝕜] H} (hW : Isometry W) :
    ↥(wanderingSubspace (W.restrict (woldShiftSubspace_mapsTo W))) ≃ₗᵢ[𝕜]
      ↥(woldWanderingSubspace W) where
  toFun x := ⟨(x.1 : H), (mem_restrict_woldShiftSubspace_wandering_iff hW x.1).mp x.2⟩
  invFun y :=
    ⟨⟨(y : H), woldWanderingSubspace_le_woldShiftSubspace W y.2⟩,
      (mem_restrict_woldShiftSubspace_wandering_iff hW _).mpr y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Definitional formula for
`PaperLib.ContinuousLinearMap.restrictWoldShiftSubspaceWanderingEquiv`. -/
theorem restrictWoldShiftSubspaceWanderingEquiv_def {W : H →L[𝕜] H} (hW : Isometry W)
    (x : ↥(wanderingSubspace (W.restrict (woldShiftSubspace_mapsTo W)))) :
    (restrictWoldShiftSubspaceWanderingEquiv hW x : H) = (x.1 : H) := (rfl)

/-- Evaluation of `PaperLib.ContinuousLinearMap.restrictWoldShiftSubspaceWanderingEquiv`. -/
@[simp, grind =]
theorem restrictWoldShiftSubspaceWanderingEquiv_apply {W : H →L[𝕜] H} (hW : Isometry W)
    (x : ↥(wanderingSubspace (W.restrict (woldShiftSubspace_mapsTo W)))) :
    (restrictWoldShiftSubspaceWanderingEquiv hW x : H) = (x.1 : H) := (rfl)

/-- Evaluation of `(PaperLib.ContinuousLinearMap.restrictWoldShiftSubspaceWanderingEquiv hW).symm`.
-/
@[simp, grind =]
theorem restrictWoldShiftSubspaceWanderingEquiv_symm_apply {W : H →L[𝕜] H} (hW : Isometry W)
    (y : ↥(woldWanderingSubspace W)) :
    (((restrictWoldShiftSubspaceWanderingEquiv hW).symm y).1 : H) = (y : H) := (rfl)

private def pureIsometryModelEquiv {M ι : Type*} [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
    [CompleteSpace M] {V : M →L[𝕜] M} (hV : IsPureIsometry V)
    (b : _root_.HilbertBasis ι 𝕜 ↥(wanderingSubspace V)) :
    M ≃ₗᵢ[𝕜] _root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 :=
  (woldEquiv hV).trans
    ((lpCongr (fun _ : ℕ ↦ b.repr)).trans PaperLib.lp.swapNatLinearIsometryEquiv)

private theorem conj_pureIsometryModelEquiv {M ι : Type*} [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [CompleteSpace M] {V : M →L[𝕜] M} (hV : IsPureIsometry V)
    (b : _root_.HilbertBasis ι 𝕜 ↥(wanderingSubspace V)) :
    (pureIsometryModelEquiv hV b :
        M →L[𝕜] _root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2) ∘L
      V ∘L
      ((pureIsometryModelEquiv hV b).symm :
        _root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 →L[𝕜] M) =
      _root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜) := by
  let e₁ := (woldEquiv hV).toLinearIsometry.toContinuousLinearMap
  let e₁s := (woldEquiv hV).symm.toLinearIsometry.toContinuousLinearMap
  let e₂ := (lpCongr (fun _ : ℕ ↦ b.repr)).toLinearIsometry.toContinuousLinearMap
  let e₂s := (lpCongr (fun _ : ℕ ↦ b.repr)).symm.toLinearIsometry.toContinuousLinearMap
  let e₃ :=
    (PaperLib.lp.swapNatLinearIsometryEquiv (ι := ι)
      (𝕜 := 𝕜)).toLinearIsometry.toContinuousLinearMap
  let e₃s :=
    (PaperLib.lp.swapNatLinearIsometryEquiv (ι := ι)
      (𝕜 := 𝕜)).symm.toLinearIsometry.toContinuousLinearMap
  have h1 : e₁ ∘L V ∘L e₁s = InnerProductSpace.lpRightShift 𝕜 ↥(wanderingSubspace V) :=
    conj_woldEquiv_eq_lpRightShift hV
  have h2 : e₂ ∘L InnerProductSpace.lpRightShift 𝕜 ↥(wanderingSubspace V) ∘L e₂s =
      InnerProductSpace.lpRightShift 𝕜 (_root_.lp (fun _ : ι ↦ 𝕜) 2) :=
    conj_lpCongr_lpRightShift b.repr
  have h3 : e₃ ∘L InnerProductSpace.lpRightShift 𝕜 (_root_.lp (fun _ : ι ↦ 𝕜) 2) ∘L e₃s =
      _root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜) :=
    PaperLib.lp.conj_swapNat_lpRightShift
  have he : (pureIsometryModelEquiv hV b :
      M →L[𝕜] _root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2) = e₃ ∘L e₂ ∘L e₁ := by
    ext; exact (rfl)
  have hesymm : ((pureIsometryModelEquiv hV b).symm :
      _root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 →L[𝕜] M) = e₁s ∘L e₂s ∘L e₃s := by
    ext; exact (rfl)
  calc (pureIsometryModelEquiv hV b : _ →L[𝕜] _) ∘L V ∘L
          ((pureIsometryModelEquiv hV b).symm : _ →L[𝕜] M)
      = e₃ ∘L (e₂ ∘L (e₁ ∘L V ∘L e₁s) ∘L e₂s) ∘L e₃s := by
          rw [he, hesymm]; simp only [comp_assoc]
    _ = e₃ ∘L InnerProductSpace.lpRightShift 𝕜 (_root_.lp (fun _ : ι ↦ 𝕜) 2) ∘L e₃s := by
          rw [h1, h2]
    _ = _root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜) := h3

private lemma blockOp_diag_eq_prodMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₂) :
    blockOp A 0 0 B =
      (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).symm.toContinuousLinearMap ∘L
        (A.prodMap B) ∘L
        (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).toContinuousLinearMap := by
  ext x
  apply WithLp.ofLp_injective 2
  simp [Prod.map]

/-- **Davidson's cardinal Wold decomposition.** Every isometry `W : H →L[𝕜] H` on a complete
Hilbert space `H : Type u` is unitarily equivalent to the orthogonal direct sum of the ampliated
unilateral shift `lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)` (for a cardinal
`α = #ι` equal to the Hilbert dimension of `woldWanderingSubspace W`) and the unitary restriction
`U` of `W` to `woldUnitarySubspace W`. -/
theorem exists_woldDecomposition_cardinal {W : H →L[𝕜] H} (hW : Isometry W) :
    let _ : CompleteSpace ↥(woldUnitarySubspace W) := completeSpace_woldUnitarySubspace hW
    ∃ (α : Cardinal.{u}) (ι : Type u) (_ : #ι = α)
      (U : unitary (↥(woldUnitarySubspace W) →L[𝕜] ↥(woldUnitarySubspace W)))
      (Φ : H ≃ₗᵢ[𝕜]
        WithLp 2 (_root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 ×
          ↥(woldUnitarySubspace W))),
      (Φ : H →L[𝕜]
          WithLp 2 (_root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 ×
            ↥(woldUnitarySubspace W))) ∘L
        W ∘L
        (Φ.symm :
          WithLp 2 (_root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 ×
            ↥(woldUnitarySubspace W)) →L[𝕜] H) =
        (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap ∘L
          ((_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)).prodMap
            (U : ↥(woldUnitarySubspace W) →L[𝕜] ↥(woldUnitarySubspace W))) ∘L
          (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap := by
  let _ : CompleteSpace ↥(woldUnitarySubspace W) := completeSpace_woldUnitarySubspace hW
  obtain ⟨w, b, _⟩ := exists_hilbertBasis 𝕜 ↥(woldWanderingSubspace W)
  let ι : Type u := ↥w
  let α : Cardinal.{u} := #ι
  let W_s := W.restrict (woldShiftSubspace_mapsTo W)
  have hW_s : IsPureIsometry W_s :=
    (isUnilateralShift_restrict_woldShiftSubspace hW).isPureIsometry
  let bw : _root_.HilbertBasis ι 𝕜 ↥(wanderingSubspace W_s) :=
    b.mapₗᵢ (restrictWoldShiftSubspaceWanderingEquiv hW).symm
  let e_shift := pureIsometryModelEquiv hW_s bw
  let e_unit : ↥(woldShiftSubspace W)ᗮ ≃ₗᵢ[𝕜] ↥(woldUnitarySubspace W) :=
    LinearIsometryEquiv.ofEq _ _ (orthogonal_woldShiftSubspace_eq_woldUnitarySubspace hW)
  let U : unitary (↥(woldUnitarySubspace W) →L[𝕜] ↥(woldUnitarySubspace W)) :=
    ⟨W.restrict (woldUnitarySubspace_mapsTo W), restrict_woldUnitarySubspace_mem_unitary hW⟩
  let Φ : H ≃ₗᵢ[𝕜]
      WithLp 2 (_root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 ×
        ↥(woldUnitarySubspace W)) :=
    (woldShiftSubspace W).orthogonalDecomposition.trans
      (LinearIsometryEquiv.withLpProdCongr 2 e_shift e_unit)
  refine ⟨α, ι, rfl, U, Φ, ?_⟩
  have hred := conj_orthogonalDecomposition_of_isReducing W (woldShiftSubspace W)
    (isReducing_woldShiftSubspace hW)
  have hshift_conj := conj_pureIsometryModelEquiv hW_s bw
  have hunit_conj :
      (e_unit : ↥(woldShiftSubspace W)ᗮ →L[𝕜] ↥(woldUnitarySubspace W)) ∘L
        W.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_woldShiftSubspace hW).orthogonal_mem_invtSubmodule) ∘L
        (e_unit.symm : ↥(woldUnitarySubspace W) →L[𝕜] ↥(woldShiftSubspace W)ᗮ) =
        (U : ↥(woldUnitarySubspace W) →L[𝕜] ↥(woldUnitarySubspace W)) := by
    ext x; rfl
  have hrestrict_eq :
      W.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        (isReducing_woldShiftSubspace hW).mem_invtSubmodule) = W_s := by
    ext x; rfl
  rw [hrestrict_eq, blockOp_diag_eq_prodMap] at hred
  ext p
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · have hp_red := congrArg
      (fun f ↦ (f (WithLp.toLp 2 (e_shift.symm p.ofLp.1, e_unit.symm p.ofLp.2))).ofLp.1) hred
    have hp_red' : ((woldShiftSubspace W).orthogonalDecomposition
        (W ((woldShiftSubspace W).orthogonalDecomposition.symm
          (WithLp.toLp 2 (e_shift.symm p.ofLp.1, e_unit.symm p.ofLp.2))))).ofLp.1 =
        W_s (e_shift.symm p.ofLp.1) := hp_red
    have hp_shift := congrArg (fun f ↦ f p.ofLp.1) hshift_conj
    change e_shift (((woldShiftSubspace W).orthogonalDecomposition
        (W ((woldShiftSubspace W).orthogonalDecomposition.symm
          (WithLp.toLp 2 (e_shift.symm p.ofLp.1, e_unit.symm p.ofLp.2))))).ofLp.1) =
      _root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜) p.ofLp.1
    rw [hp_red']
    exact hp_shift
  · have hp_red := congrArg
      (fun f ↦ (f (WithLp.toLp 2 (e_shift.symm p.ofLp.1, e_unit.symm p.ofLp.2))).ofLp.2) hred
    have hp_red' : ((woldShiftSubspace W).orthogonalDecomposition
        (W ((woldShiftSubspace W).orthogonalDecomposition.symm
          (WithLp.toLp 2 (e_shift.symm p.ofLp.1, e_unit.symm p.ofLp.2))))).ofLp.2 =
        W.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_woldShiftSubspace hW).orthogonal_mem_invtSubmodule)
          (e_unit.symm p.ofLp.2) := hp_red
    have hp_unit := congrArg (fun f ↦ f p.ofLp.2) hunit_conj
    change e_unit (((woldShiftSubspace W).orthogonalDecomposition
        (W ((woldShiftSubspace W).orthogonalDecomposition.symm
          (WithLp.toLp 2 (e_shift.symm p.ofLp.1, e_unit.symm p.ofLp.2))))).ofLp.2) =
      (U : ↥(woldUnitarySubspace W) →L[𝕜] ↥(woldUnitarySubspace W)) p.ofLp.2
    rw [hp_red']
    exact hp_unit

end DavidsonWold

section UnitaryConjAndUniqueness

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A linear isometric equivalence `Φ : E₁ ≃ₗᵢ[𝕜] E₂` intertwining `T₁` and `T₂` sends
`woldUnitarySubspace T₁` onto `woldUnitarySubspace T₂`. -/
theorem mem_woldUnitarySubspace_conj_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂) (x : E₁) :
    Φ x ∈ woldUnitarySubspace T₂ ↔ x ∈ woldUnitarySubspace T₁ := by
  have hpow (n : ℕ) : (T₂ ^ n) = (Φ : E₁ →L[𝕜] E₂) ∘L (T₁ ^ n) ∘L (Φ.symm : E₂ →L[𝕜] E₁) := by
    rw [← hΦ, conj_pow_linearIsometryEquiv]
  simp only [mem_woldUnitarySubspace_iff]
  refine forall_congr' fun n ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨Φ.symm y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨Φ y, ?_⟩⟩
  · apply Φ.injective
    have hy' := hy
    rw [hpow n] at hy'
    simpa [comp_apply] using hy'
  · rw [hpow n]
    simpa [comp_apply] using congrArg Φ hy

/-- Linear isometric equivalence between `woldUnitarySubspace T₁` and `woldUnitarySubspace T₂`
induced by a conjugating equivalence `Φ : E₁ ≃ₗᵢ[𝕜] E₂`. -/
def woldUnitarySubspaceEquivOfConj {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂) :
    ↥(woldUnitarySubspace T₁) ≃ₗᵢ[𝕜] ↥(woldUnitarySubspace T₂) where
  toFun x := ⟨Φ x.1, (mem_woldUnitarySubspace_conj_iff Φ hΦ x.1).mpr x.2⟩
  invFun y := ⟨Φ.symm y.1, by
    rw [← mem_woldUnitarySubspace_conj_iff Φ hΦ (Φ.symm y.1), Φ.apply_symm_apply]
    exact y.2⟩
  map_add' _ _ := Subtype.ext (map_add Φ _ _)
  map_smul' _ _ := Subtype.ext (map_smul Φ _ _)
  left_inv _ := Subtype.ext (Φ.symm_apply_apply _)
  right_inv _ := Subtype.ext (Φ.apply_symm_apply _)
  norm_map' _ := Φ.norm_map _

/-- Definitional coordinate formula for
`PaperLib.ContinuousLinearMap.woldUnitarySubspaceEquivOfConj`. -/
theorem woldUnitarySubspaceEquivOfConj_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂)
    (x : ↥(woldUnitarySubspace T₁)) :
    (woldUnitarySubspaceEquivOfConj Φ hΦ x : E₂) = Φ (x : E₁) := (rfl)

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.woldUnitarySubspaceEquivOfConj`. -/
@[simp, grind =]
theorem woldUnitarySubspaceEquivOfConj_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂)
    (x : ↥(woldUnitarySubspace T₁)) :
    (woldUnitarySubspaceEquivOfConj Φ hΦ x : E₂) = Φ (x : E₁) := (rfl)

/-- Pointwise evaluation of
`(PaperLib.ContinuousLinearMap.woldUnitarySubspaceEquivOfConj Φ hΦ).symm`. -/
@[simp, grind =]
theorem woldUnitarySubspaceEquivOfConj_symm_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂)
    (y : ↥(woldUnitarySubspace T₂)) :
    ((woldUnitarySubspaceEquivOfConj Φ hΦ).symm y : E₁) = Φ.symm (y : E₂) := (rfl)

/-- A linear isometric equivalence `Φ : E₁ ≃ₗᵢ[𝕜] E₂` intertwining `T₁` and `T₂` sends
`woldWanderingSubspace T₁` onto `woldWanderingSubspace T₂`. -/
theorem mem_woldWanderingSubspace_conj_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂) (x : E₁) :
    Φ x ∈ woldWanderingSubspace T₂ ↔ x ∈ woldWanderingSubspace T₁ := by
  rw [woldWanderingSubspace_def, woldWanderingSubspace_def,
    Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · rintro hx _ ⟨z, rfl⟩
    change ⟪T₁ z, x⟫_𝕜 = 0
    rw [← Φ.inner_map_map (T₁ z) x]
    have hT2 : T₂ (Φ z) = Φ (T₁ z) := by
      have h := DFunLike.congr_fun hΦ (Φ z)
      simpa [comp_apply] using h.symm
    rw [← hT2]
    exact hx (T₂ (Φ z)) ⟨Φ z, rfl⟩
  · rintro hx _ ⟨z, rfl⟩
    change ⟪T₂ z, Φ x⟫_𝕜 = 0
    have hT2 : T₂ z = Φ (T₁ (Φ.symm z)) := by
      have h := DFunLike.congr_fun hΦ z
      simpa [comp_apply] using h.symm
    rw [hT2, Φ.inner_map_map]
    exact hx (T₁ (Φ.symm z)) ⟨Φ.symm z, rfl⟩

/-- Linear isometric equivalence between `woldWanderingSubspace T₁` and `woldWanderingSubspace T₂`
induced by a conjugating equivalence `Φ : E₁ ≃ₗᵢ[𝕜] E₂`. -/
def woldWanderingSubspaceEquivOfConj {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂) :
    ↥(woldWanderingSubspace T₁) ≃ₗᵢ[𝕜] ↥(woldWanderingSubspace T₂) where
  toFun x := ⟨Φ x.1, (mem_woldWanderingSubspace_conj_iff Φ hΦ x.1).mpr x.2⟩
  invFun y := ⟨Φ.symm y.1, by
    rw [← mem_woldWanderingSubspace_conj_iff Φ hΦ (Φ.symm y.1), Φ.apply_symm_apply]
    exact y.2⟩
  map_add' _ _ := Subtype.ext (map_add Φ _ _)
  map_smul' _ _ := Subtype.ext (map_smul Φ _ _)
  left_inv _ := Subtype.ext (Φ.symm_apply_apply _)
  right_inv _ := Subtype.ext (Φ.apply_symm_apply _)
  norm_map' _ := Φ.norm_map _

/-- Definitional coordinate formula for
`PaperLib.ContinuousLinearMap.woldWanderingSubspaceEquivOfConj`. -/
theorem woldWanderingSubspaceEquivOfConj_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂)
    (x : ↥(woldWanderingSubspace T₁)) :
    (woldWanderingSubspaceEquivOfConj Φ hΦ x : E₂) = Φ (x : E₁) := (rfl)

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.woldWanderingSubspaceEquivOfConj`. -/
@[simp, grind =]
theorem woldWanderingSubspaceEquivOfConj_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂)
    (x : ↥(woldWanderingSubspace T₁)) :
    (woldWanderingSubspaceEquivOfConj Φ hΦ x : E₂) = Φ (x : E₁) := (rfl)

/-- Pointwise evaluation of
`(PaperLib.ContinuousLinearMap.woldWanderingSubspaceEquivOfConj Φ hΦ).symm`. -/
@[simp, grind =]
theorem woldWanderingSubspaceEquivOfConj_symm_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (Φ : E₁ ≃ₗᵢ[𝕜] E₂)
    (hΦ : (Φ : E₁ →L[𝕜] E₂) ∘L T₁ ∘L (Φ.symm : E₂ →L[𝕜] E₁) = T₂)
    (y : ↥(woldWanderingSubspace T₂)) :
    ((woldWanderingSubspaceEquivOfConj Φ hΦ).symm y : E₁) = Φ.symm (y : E₂) := (rfl)

private def woldDiagOp {S M : Type*}
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    (T : S →L[𝕜] S) (U : unitary (M →L[𝕜] M)) :
    WithLp 2 (S × M) →L[𝕜] WithLp 2 (S × M) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 S M).symm.toContinuousLinearMap ∘L
    (T.prodMap (U : M →L[𝕜] M)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 𝕜 S M).toContinuousLinearMap

private lemma woldDiagOp_fst {S M : Type*}
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    (T : S →L[𝕜] S) (U : unitary (M →L[𝕜] M)) (x : WithLp 2 (S × M)) :
    (woldDiagOp T U x).ofLp.1 = T x.ofLp.1 := (rfl)

private lemma woldDiagOp_snd {S M : Type*}
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    (T : S →L[𝕜] S) (U : unitary (M →L[𝕜] M)) (x : WithLp 2 (S × M)) :
    (woldDiagOp T U x).ofLp.2 = (U : M →L[𝕜] M) x.ofLp.2 := (rfl)

private lemma woldDiagOp_toLp {S M : Type*}
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    (T : S →L[𝕜] S) (U : unitary (M →L[𝕜] M)) (s : S) (m : M) :
    woldDiagOp T U (WithLp.toLp 2 (s, m)) = WithLp.toLp 2 (T s, (U : M →L[𝕜] M) m) := (rfl)

private lemma isometry_woldDiagOp {S M : Type*}
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    {T : S →L[𝕜] S} (hT : Isometry T) (U : unitary (M →L[𝕜] M)) :
    Isometry (woldDiagOp T U) := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  intro x
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖(woldDiagOp T U x).ofLp.1‖ ^ 2 + ‖(woldDiagOp T U x).ofLp.2‖ ^ 2 =
    ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2
  rw [woldDiagOp_fst, woldDiagOp_snd]
  have hS : ‖T x.ofLp.1‖ = ‖x.ofLp.1‖ := hT.norm_map_of_map_zero (map_zero _) _
  have hU : ‖(U : M →L[𝕜] M) x.ofLp.2‖ = ‖x.ofLp.2‖ :=
    (Unitary.linearIsometryEquiv U).isometry.norm_map_of_map_zero (map_zero _) _
  rw [hS, hU]

private lemma woldDiagOp_unitarySubspace {S M : Type*}
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [CompleteSpace S]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    {T : S →L[𝕜] S} (hT : IsUnilateralShift T) (U : unitary (M →L[𝕜] M)) :
    woldUnitarySubspace (woldDiagOp T U) =
      LinearMap.ker (WithLp.fstL 2 𝕜 S M).toLinearMap := by
  let X := WithLp 2 (S × M)
  let A := woldDiagOp T U
  let H₀ : Submodule 𝕜 X := LinearMap.ker (WithLp.fstL 2 𝕜 S M).toLinearMap
  let H₁ : Submodule 𝕜 X := LinearMap.ker (WithLp.sndL 2 𝕜 S M).toLinearMap
  have hH₀ : IsClosed (H₀ : Set X) := (WithLp.fstL 2 𝕜 S M).isClosed_ker
  have : CompleteSpace H₀ := hH₀.completeSpace_coe
  have hH₁ : IsClosed (H₁ : Set X) := (WithLp.sndL 2 𝕜 S M).isClosed_ker
  have : CompleteSpace H₁ := hH₁.completeSpace_coe
  have horth : H₀.IsOrtho H₁ := by
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx y hy
    have hx0 : x.ofLp.1 = 0 := hx
    have hy0 : y.ofLp.2 = 0 := hy
    rw [WithLp.prod_inner_apply, hx0, hy0, inner_zero_left, inner_zero_right, add_zero]
  have htop : H₀ ⊔ H₁ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = WithLp.toLp 2 (0, x.ofLp.2) + WithLp.toLp 2 (x.ofLp.1, 0) :=
      WithLp.ofLp_injective 2 (Prod.ext (zero_add _).symm (add_zero _).symm)
    rw [hx]
    refine Submodule.add_mem_sup ?_ ?_
    · change (WithLp.toLp 2 (0, x.ofLp.2)).ofLp.1 = 0; rfl
    · change (WithLp.toLp 2 (x.ofLp.1, 0)).ofLp.2 = 0; rfl
  have h0 : ∀ x ∈ H₀, A x ∈ H₀ := fun x hx ↦ by
    have hx0 : x.ofLp.1 = 0 := hx
    change (A x).ofLp.1 = 0
    rw [woldDiagOp_fst, hx0, map_zero]
  have h1 : ∀ x ∈ H₁, A x ∈ H₁ := fun x hx ↦ by
    have hx0 : x.ofLp.2 = 0 := hx
    change (A x).ofLp.2 = 0
    rw [woldDiagOp_snd, hx0, map_zero]
  let e₀ : ↥H₀ ≃ₗᵢ[𝕜] M :=
    { toFun := fun x ↦ x.1.ofLp.2
      invFun := fun m ↦ ⟨WithLp.toLp 2 (0, m), rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦
        Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (x.2 : x.1.ofLp.1 = 0).symm rfl))
      right_inv := fun _ ↦ rfl
      norm_map' := fun x ↦ by
        change ‖x.1.ofLp.2‖ = ‖x‖
        have hx0 : x.1.ofLp.1 = 0 := x.2
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe x,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖x.1.ofLp.2‖ ^ 2 = ‖x.1.ofLp.1‖ ^ 2 + ‖x.1.ofLp.2‖ ^ 2
        rw [hx0, norm_zero, zero_pow two_ne_zero, zero_add] }
  have hunit : A.restrict h0 ∈ unitary (↥H₀ →L[𝕜] ↥H₀) := by
    let u₀ : ↥H₀ ≃ₗᵢ[𝕜] ↥H₀ := (e₀.trans (Unitary.linearIsometryEquiv U)).trans e₀.symm
    have hu₀ : (u₀ : ↥H₀ →L[𝕜] ↥H₀) = A.restrict h0 := by
      ext x
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change (0 : S) = (A x.1).ofLp.1
        rw [woldDiagOp_fst, show x.1.ofLp.1 = 0 from x.2, map_zero]
      · rfl
    rw [← hu₀, ← Unitary.coe_symm_linearIsometryEquiv_apply u₀]
    exact (Unitary.linearIsometryEquiv.symm u₀).property
  let e₁ : ↥H₁ ≃ₗᵢ[𝕜] S :=
    { toFun := fun x ↦ x.1.ofLp.1
      invFun := fun s ↦ ⟨WithLp.toLp 2 (s, 0), rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦
        Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (x.2 : x.1.ofLp.2 = 0).symm))
      right_inv := fun _ ↦ rfl
      norm_map' := fun x ↦ by
        change ‖x.1.ofLp.1‖ = ‖x‖
        have hx0 : x.1.ofLp.2 = 0 := x.2
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe x,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖x.1.ofLp.1‖ ^ 2 = ‖x.1.ofLp.1‖ ^ 2 + ‖x.1.ofLp.2‖ ^ 2
        rw [hx0, norm_zero, zero_pow two_ne_zero, add_zero] }
  have hS_conj :
      (e₁.symm.toLinearIsometry.toContinuousLinearMap) ∘L T ∘L
        (e₁.toLinearIsometry.toContinuousLinearMap) = A.restrict h1 := by
    ext x
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · change (0 : M) = (A x.1).ofLp.2
      rw [woldDiagOp_snd, show x.1.ofLp.2 = 0 from x.2, map_zero]
  have hshift : IsUnilateralShift (A.restrict h1) := by
    rw [← hS_conj]
    exact hT.conj_linearIsometryEquiv e₁.symm
  exact (woldDecomposition_unique_of_unitary (isometry_woldDiagOp hT.isometry U)
    hH₁ horth htop h0 h1 hunit hshift).1.symm

private abbrev woldModelOp {ι M : Type*} [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
    [CompleteSpace M] (U : unitary (M →L[𝕜] M)) :=
  woldDiagOp (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)) U

private lemma fst_eq_zero_of_mem_woldModelOp_unitarySubspace {ι M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    {U : unitary (M →L[𝕜] M)}
    {x : WithLp 2 (_root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × M)}
    (hx : x ∈ woldUnitarySubspace (woldModelOp (𝕜 := 𝕜) (ι := ι) U)) : x.ofLp.1 = 0 := by
  rw [woldDiagOp_unitarySubspace isUnilateralShift_ampliation_lpRightShift U] at hx
  exact hx

private def woldModelUnitarySubspaceEquiv {ι M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [CompleteSpace M] (U : unitary (M →L[𝕜] M)) :
    ↥(woldUnitarySubspace (woldModelOp (𝕜 := 𝕜) (ι := ι) U)) ≃ₗᵢ[𝕜] M where
  toFun x := x.1.ofLp.2
  invFun m := ⟨WithLp.toLp 2 (0, m), by
    rw [woldDiagOp_unitarySubspace isUnilateralShift_ampliation_lpRightShift U]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (WithLp.ofLp_injective 2
    (Prod.ext (fst_eq_zero_of_mem_woldModelOp_unitarySubspace x.2).symm rfl))
  right_inv _ := rfl
  norm_map' x := by
    change ‖x.1.ofLp.2‖ = ‖x‖
    have hx0 := fst_eq_zero_of_mem_woldModelOp_unitarySubspace x.2
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe x,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.1.ofLp.2‖ ^ 2 = ‖x.1.ofLp.1‖ ^ 2 + ‖x.1.ofLp.2‖ ^ 2
    rw [hx0, norm_zero, zero_pow two_ne_zero, zero_add]

private lemma snd_eq_zero_of_mem_woldModelOp_wanderingSubspace {ι M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    {U : unitary (M →L[𝕜] M)}
    {x : WithLp 2 (_root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × M)}
    (hx : x ∈ woldWanderingSubspace (woldModelOp (𝕜 := 𝕜) (ι := ι) U)) : x.ofLp.2 = 0 := by
  have hsurj : Function.Surjective (U : M →L[𝕜] M) :=
    (Unitary.linearIsometryEquiv U).surjective
  obtain ⟨m, hm⟩ := hsurj x.ofLp.2
  have hx' := (Submodule.mem_orthogonal _ _).mp hx
    (woldModelOp (𝕜 := 𝕜) (ι := ι) U (WithLp.toLp 2 (0, m))) ⟨WithLp.toLp 2 (0, m), rfl⟩
  rw [woldDiagOp_toLp, map_zero, WithLp.prod_inner_apply] at hx'
  change ⟪(0 : _root_.lp (fun _ : ι ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2), x.ofLp.1⟫_𝕜 +
    ⟪(U : M →L[𝕜] M) m, x.ofLp.2⟫_𝕜 = 0 at hx'
  rw [inner_zero_left, zero_add, hm] at hx'
  exact inner_self_eq_zero.mp hx'

private def woldModelWanderingSubspaceEquiv {ι M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [CompleteSpace M] (U : unitary (M →L[𝕜] M)) :
    ↥(woldWanderingSubspace (woldModelOp (𝕜 := 𝕜) (ι := ι) U)) ≃ₗᵢ[𝕜]
      ↥(woldWanderingSubspace (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)))
    where
  toFun x := ⟨x.1.ofLp.1, by
    rw [woldWanderingSubspace_def, Submodule.mem_orthogonal]
    rintro _ ⟨f, rfl⟩
    have hx := (Submodule.mem_orthogonal _ _).mp x.2
      (woldModelOp (𝕜 := 𝕜) (ι := ι) U (WithLp.toLp 2 (f, 0))) ⟨WithLp.toLp 2 (f, 0), rfl⟩
    rw [woldDiagOp_toLp, map_zero, WithLp.prod_inner_apply] at hx
    change ⟪_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜) f, x.1.ofLp.1⟫_𝕜 +
      ⟪(0 : M), x.1.ofLp.2⟫_𝕜 = 0 at hx
    rwa [inner_zero_left, add_zero] at hx⟩
  invFun f := ⟨WithLp.toLp 2 (f.1, 0), by
    rw [woldWanderingSubspace_def, Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    have hf := (Submodule.mem_orthogonal _ _).mp f.2
      (_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜) z.ofLp.1) ⟨z.ofLp.1, rfl⟩
    change ⟪woldModelOp (𝕜 := 𝕜) (ι := ι) U z, WithLp.toLp 2 (f.1, 0)⟫_𝕜 = 0
    rw [WithLp.prod_inner_apply, woldDiagOp_fst, woldDiagOp_snd]
    change ⟪_root_.lp.ampliation ι 2 (InnerProductSpace.lpRightShift 𝕜 𝕜) z.ofLp.1, f.1⟫_𝕜 +
      ⟪(U : M →L[𝕜] M) z.ofLp.2, (0 : M)⟫_𝕜 = 0
    rw [inner_zero_right, add_zero]
    exact hf⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (WithLp.ofLp_injective 2
    (Prod.ext rfl (snd_eq_zero_of_mem_woldModelOp_wanderingSubspace x.2).symm))
  right_inv _ := rfl
  norm_map' x := by
    change ‖x.1.ofLp.1‖ = ‖x‖
    have hsnd := snd_eq_zero_of_mem_woldModelOp_wanderingSubspace x.2
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe x,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.1.ofLp.1‖ ^ 2 = ‖x.1.ofLp.1‖ ^ 2 + ‖x.1.ofLp.2‖ ^ 2
    rw [hsnd, norm_zero, zero_pow two_ne_zero, add_zero]

/-- Uniqueness of the cardinal multiplicity and unitary equivalence class for Davidson's Wold
model: if two direct sums `(lp.ampliation ι₁ 2 S) ⊕ U₁` and `(lp.ampliation ι₂ 2 S) ⊕ U₂`
with `U₁, U₂` unitary are unitarily equivalent, then `#ι₁ = #ι₂` (up to universe lifting) and
`U₁` is unitarily equivalent to `U₂`. -/
theorem woldMultiplicity_eq_of_equiv_models
    {ι₁ : Type u₁} {ι₂ : Type u₂} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (U₁ : unitary (H₁ →L[𝕜] H₁)) (U₂ : unitary (H₂ →L[𝕜] H₂))
    (Φ : WithLp 2 (_root_.lp (fun _ : ι₁ ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × H₁) ≃ₗᵢ[𝕜]
      WithLp 2 (_root_.lp (fun _ : ι₂ ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × H₂))
    (hΦ : (Φ : _ →L[𝕜] _) ∘L
        ((WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap ∘L
          ((_root_.lp.ampliation ι₁ 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)).prodMap
            (U₁ : H₁ →L[𝕜] H₁)) ∘L
          (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap) ∘L
        (Φ.symm : _ →L[𝕜] _) =
        ((WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap ∘L
          ((_root_.lp.ampliation ι₂ 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)).prodMap
            (U₂ : H₂ →L[𝕜] H₂)) ∘L
          (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap)) :
    Cardinal.lift.{u₂} #ι₁ = Cardinal.lift.{u₁} #ι₂ ∧
      ∃ Ψ : H₁ ≃ₗᵢ[𝕜] H₂,
        (Ψ : H₁ →L[𝕜] H₂) ∘L (U₁ : H₁ →L[𝕜] H₁) ∘L (Ψ.symm : H₂ →L[𝕜] H₁) =
          (U₂ : H₂ →L[𝕜] H₂) := by
  have hΦ' : (Φ : _ →L[𝕜] _) ∘L woldModelOp (𝕜 := 𝕜) (ι := ι₁) U₁ ∘L (Φ.symm : _ →L[𝕜] _) =
      woldModelOp (𝕜 := 𝕜) (ι := ι₂) U₂ := hΦ
  let b₁ : _root_.HilbertBasis ι₁ 𝕜
      ↥(woldWanderingSubspace (woldModelOp (𝕜 := 𝕜) (ι := ι₁) U₁)) :=
    (wanderingSubspaceHilbertBasisAmpliationLpRightShift ι₁ 𝕜).mapₗᵢ
      (woldModelWanderingSubspaceEquiv U₁).symm
  let b₂ : _root_.HilbertBasis ι₂ 𝕜
      ↥(woldWanderingSubspace (woldModelOp (𝕜 := 𝕜) (ι := ι₂) U₂)) :=
    (wanderingSubspaceHilbertBasisAmpliationLpRightShift ι₂ 𝕜).mapₗᵢ
      (woldModelWanderingSubspaceEquiv U₂).symm
  let Φw := woldWanderingSubspaceEquivOfConj Φ hΦ'
  have hcard := PaperLib.HilbertBasis.cardinal_eq_of_linearIsometryEquiv Φw b₁ b₂
  let e₁ := (woldModelUnitarySubspaceEquiv (𝕜 := 𝕜) (ι := ι₁) U₁).symm
  let Φu := woldUnitarySubspaceEquivOfConj Φ hΦ'
  let e₂ := woldModelUnitarySubspaceEquiv (𝕜 := 𝕜) (ι := ι₂) U₂
  let Ψ : H₁ ≃ₗᵢ[𝕜] H₂ := e₁.trans (Φu.trans e₂)
  refine ⟨hcard, Ψ, ?_⟩
  have hcomm (h : H₁) : Ψ ((U₁ : H₁ →L[𝕜] H₁) h) = (U₂ : H₂ →L[𝕜] H₂) (Ψ h) := by
    have hΦh := DFunLike.congr_fun hΦ' (Φ (WithLp.toLp 2 (0, h)))
    have hstep : Φ (WithLp.toLp 2 (0, (U₁ : H₁ →L[𝕜] H₁) h)) =
        woldModelOp (𝕜 := 𝕜) (ι := ι₂) U₂ (Φ (WithLp.toLp 2 (0, h))) := by
      have h1 : (Φ : _ →L[𝕜] _)
          (woldModelOp (𝕜 := 𝕜) (ι := ι₁) U₁ (Φ.symm (Φ (WithLp.toLp 2 (0, h))))) =
          woldModelOp (𝕜 := 𝕜) (ι := ι₂) U₂ (Φ (WithLp.toLp 2 (0, h))) := hΦh
      rw [Φ.symm_apply_apply, woldDiagOp_toLp, map_zero] at h1
      exact h1
    have hsnd := congrArg
      (fun z : WithLp 2 (_root_.lp (fun _ : ι₂ ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × H₂) ↦
        z.ofLp.2) hstep
    rw [woldDiagOp_snd] at hsnd
    exact hsnd
  ext h₂
  simpa [comp_apply] using hcomm (Ψ.symm h₂)

/-- Uniqueness of Davidson's cardinal Wold decomposition: if an operator `W : H →L[𝕜] H` is
unitarily equivalent to both `(lp.ampliation ι₁ 2 S) ⊕ U₁` and `(lp.ampliation ι₂ 2 S) ⊕ U₂`
with `U₁, U₂` unitary, then `#ι₁ = #ι₂` (up to universe lifting) and `U₁` is unitarily
equivalent to `U₂`. -/
theorem woldMultiplicity_eq_of_equiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ι₁ : Type u₁} {ι₂ : Type u₂} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (W : H →L[𝕜] H) (U₁ : unitary (H₁ →L[𝕜] H₁)) (U₂ : unitary (H₂ →L[𝕜] H₂))
    (Φ₁ : H ≃ₗᵢ[𝕜] WithLp 2 (_root_.lp (fun _ : ι₁ ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × H₁))
    (Φ₂ : H ≃ₗᵢ[𝕜] WithLp 2 (_root_.lp (fun _ : ι₂ ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × H₂))
    (hΦ₁ : (Φ₁ : H →L[𝕜] _) ∘L W ∘L (Φ₁.symm : _ →L[𝕜] H) =
      (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap ∘L
        ((_root_.lp.ampliation ι₁ 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)).prodMap
          (U₁ : H₁ →L[𝕜] H₁)) ∘L
        (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap)
    (hΦ₂ : (Φ₂ : H →L[𝕜] _) ∘L W ∘L (Φ₂.symm : _ →L[𝕜] H) =
      (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap ∘L
        ((_root_.lp.ampliation ι₂ 2 (InnerProductSpace.lpRightShift 𝕜 𝕜)).prodMap
          (U₂ : H₂ →L[𝕜] H₂)) ∘L
        (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap) :
    Cardinal.lift.{u₂} #ι₁ = Cardinal.lift.{u₁} #ι₂ ∧
      ∃ Ψ : H₁ ≃ₗᵢ[𝕜] H₂,
        (Ψ : H₁ →L[𝕜] H₂) ∘L (U₁ : H₁ →L[𝕜] H₁) ∘L (Ψ.symm : H₂ →L[𝕜] H₁) =
          (U₂ : H₂ →L[𝕜] H₂) := by
  let Φ : WithLp 2 (_root_.lp (fun _ : ι₁ ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × H₁) ≃ₗᵢ[𝕜]
      WithLp 2 (_root_.lp (fun _ : ι₂ ↦ _root_.lp (fun _ : ℕ ↦ 𝕜) 2) 2 × H₂) :=
    Φ₁.symm.trans Φ₂
  have hΦ : (Φ : _ →L[𝕜] _) ∘L woldModelOp (𝕜 := 𝕜) (ι := ι₁) U₁ ∘L (Φ.symm : _ →L[𝕜] _) =
      woldModelOp (𝕜 := 𝕜) (ι := ι₂) U₂ := by
    ext x
    have h1 := DFunLike.congr_fun hΦ₁ (Φ₁ (Φ₂.symm x))
    have hcancel : (Φ₁.symm : _ →L[𝕜] H) (Φ₁ (Φ₂.symm x)) = Φ₂.symm x := Φ₁.symm_apply_apply _
    have h1' : (Φ₁ : H →L[𝕜] _) (W ((Φ₁.symm : _ →L[𝕜] H) (Φ₁ (Φ₂.symm x)))) =
        woldModelOp (𝕜 := 𝕜) (ι := ι₁) U₁ (Φ₁ (Φ₂.symm x)) := h1
    rw [hcancel] at h1'
    have hW : W (Φ₂.symm x) = Φ₁.symm (woldModelOp (𝕜 := 𝕜) (ι := ι₁) U₁ (Φ₁ (Φ₂.symm x))) :=
      Φ₁.injective (by rw [Φ₁.apply_symm_apply]; exact h1')
    have h2 := DFunLike.congr_fun hΦ₂ x
    have h2' : Φ₂ (W (Φ₂.symm x)) = woldModelOp (𝕜 := 𝕜) (ι := ι₂) U₂ x := h2
    rw [hW] at h2'
    exact h2'
  exact woldMultiplicity_eq_of_equiv_models U₁ U₂ Φ hΦ

end UnitaryConjAndUniqueness

end PaperLib.ContinuousLinearMap

end
