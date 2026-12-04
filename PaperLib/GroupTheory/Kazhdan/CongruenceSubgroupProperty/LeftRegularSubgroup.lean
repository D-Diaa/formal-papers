module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Lp.Reindex
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Subgroup Restriction of Left Regular Representations and Kesten's Free-Group Bound

For a group `G` and a scalar field `𝕜` satisfying `RCLike 𝕜`, this file extends any continuous
representation `ρ : ContRepresentation 𝕜 G E` to a `𝕜`-algebra homomorphism
`PaperLib.ContRepresentation.asAlgebraHom ρ : MonoidAlgebra 𝕜 G →ₐ[𝕜] (E →L[𝕜] E)`, constructs
the discrete left regular representation `PaperLib.ContRepresentation.discreteLeftRegular 𝕜 G` on
`lp (fun _ : G ↦ 𝕜) 2` without any measurable-space structure on `G`, and bridges it isometrically
representation `(MeasureTheory.Measure.count : MeasureTheory.Measure G).leftRegular 𝕜 𝕜 2` when `G`
carries a discrete measurable space.

For any subgroup `H ≤ G`, decomposing `G` into right cosets `H \ G` gives a `𝕜`-linear isometric
equivalence `PaperLib.ContRepresentation.l2RightCosetEquiv` between `lp (fun _ : G ↦ 𝕜) 2` and the
Hilbert direct sum `lp (fun _ : Quotient (QuotientGroup.rightRel H) ↦ lp (fun _ : H ↦ 𝕜) 2) 2`
intertwining the restricted left regular action with `lp.ampliation`. Consequently, the
group-algebra operator norm is preserved under subgroup inclusions and arbitrary injective group
homomorphisms. Finally, on the rank-`2` free group `FreeGroup (Fin 2)`, Kesten's symmetric
generator sum has left-regular operator norm at most `2 * Real.sqrt 3 < 4`.

## Main declarations

* `PaperLib.LinearIsometryEquiv.lpCurry`: product currying linear isometric equivalence for `lp`
  spaces (building on `LinearIsometryEquiv.lpCongrLeft` from `TauCeti.Analysis.Normed.Lp.Reindex`).
* `PaperLib.QuotientGroup.rightCosetEquiv`, `PaperLib.QuotientGroup.bijective_mul_out_rightRel`:
  canonical bijection `H × Quotient (QuotientGroup.rightRel H) ≃ G` given by
  `(h, q) ↦ (h : G) * Quotient.out q`.
* `PaperLib.ContRepresentation.asAlgebraHom`, `PaperLib.ContRepresentation.asAlgebraHom_single`,
  `PaperLib.ContRepresentation.asAlgebraHom_of`,
  `PaperLib.ContRepresentation.asAlgebraHom_restrict`: `𝕜`-algebra extension of a continuous
  representation to `MonoidAlgebra 𝕜 G`.
* `PaperLib.ContRepresentation.discreteLeftRegular`,
  `PaperLib.ContRepresentation.isUnitary_discreteLeftRegular`: unitary left regular representation
  of a group `G` on `lp (fun _ : G ↦ 𝕜) 2`.
* `PaperLib.ContRepresentation.lpEquivCountL2`,
  `PaperLib.ContRepresentation.norm_asAlgebraHom_count_leftRegular_eq`: isometric intertwining
  equivalence with counting-measure `Lp` on discrete measurable groups and resulting group-algebra
  operator-norm equality.
* `PaperLib.ContRepresentation.l2RightCosetEquivOfBijective`,
  `PaperLib.ContRepresentation.l2RightCosetEquiv`,
  `PaperLib.ContRepresentation.l2RightCosetEquiv_discreteLeftRegular`,
  `PaperLib.ContRepresentation.l2RightCosetEquiv_asAlgebraHom_subgroup`: right-coset Hilbert
  direct-sum decomposition intertwining subgroup left translations with `lp.ampliation`.
* `PaperLib.ContRepresentation.norm_discreteLeftRegular_asAlgebraHom_subgroup`,
  `PaperLib.ContRepresentation.norm_discreteLeftRegular_asAlgebraHom_mapDomain_of_injective`,
  `PaperLib.ContRepresentation.norm_count_leftRegular_asAlgebraHom_mapDomain_of_injective`:
  isometric invariance of left-regular group-algebra operator norms along subgroups and injective
  group homomorphisms.
* `PaperLib.FreeGroup.kestenSum`, `PaperLib.FreeGroup.norm_discreteLeftRegular_kestenSum_le`,
  `PaperLib.FreeGroup.norm_discreteLeftRegular_kestenSum_lt_four`,
  `PaperLib.FreeGroup.exists_monoidHom_norm_discreteLeftRegular_mapDomain_ne`: Kesten's
  `2 * Real.sqrt 3 < 4` operator norm bound on `FreeGroup (Fin 2)` and sharpness of injectivity for
  homomorphic pushforwards.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace lp

/-! ### Currying linear isometric equivalence on `lp` -/

namespace PaperLib.LinearIsometryEquiv

section Curry

variable (α β 𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma memℓp_two_curry_row {f : α × β → E} (hf : Memℓp f 2) (a : α) :
    Memℓp (fun b : β ↦ f (a, b)) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  exact memℓp_gen (((summable_prod_of_nonneg fun _ ↦ by positivity).mp
    ((memℓp_gen_iff hp2).mp hf)).1 a)

private lemma memℓp_two_curry {f : α × β → E} (hf : Memℓp f 2) :
    Memℓp (fun a : α ↦ (⟨fun b : β ↦ f (a, b), memℓp_two_curry_row α β E hf a⟩ :
      lp (fun _ : β ↦ E) 2)) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  obtain ⟨_, houter⟩ := (summable_prod_of_nonneg fun _ ↦ by positivity).mp
    ((memℓp_gen_iff hp2).mp hf)
  exact memℓp_gen (houter.congr fun a ↦ (lp.norm_rpow_eq_tsum hp2
    (⟨fun b : β ↦ f (a, b), memℓp_two_curry_row α β E hf a⟩ : lp (fun _ : β ↦ E) 2)).symm)

private lemma memℓp_two_uncurry (g : lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2) :
    Memℓp (fun q : α × β ↦ g q.1 q.2) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hrow : ∀ a : α, Summable fun b : β ↦ ‖g a b‖ ^ (2 : ℝ≥0∞).toReal := fun a ↦
    (memℓp_gen_iff hp2).mp (lp.memℓp (g a))
  have houter : Summable fun a : α ↦ ∑' b : β, ‖g a b‖ ^ (2 : ℝ≥0∞).toReal :=
    ((memℓp_gen_iff hp2).mp (lp.memℓp g)).congr fun a ↦ lp.norm_rpow_eq_tsum hp2 (g a)
  exact memℓp_gen ((summable_prod_of_nonneg fun _ ↦ by positivity).mpr ⟨hrow, houter⟩)

/-- Currying an `ℓ²` family indexed by `α × β` into an iterated `ℓ²` direct sum over `α` of `ℓ²`
families on `β`. -/
noncomputable def lpCurry :
    lp (fun _ : α × β ↦ E) 2 ≃ₗᵢ[𝕜] lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2 where
  toFun f := ⟨fun a ↦ ⟨fun b ↦ f (a, b), memℓp_two_curry_row α β E (lp.memℓp f) a⟩,
    memℓp_two_curry α β E (lp.memℓp f)⟩
  invFun g := ⟨fun q ↦ g q.1 q.2, memℓp_two_uncurry α β E g⟩
  left_inv f := by ext ⟨a, b⟩; rfl
  right_inv g := by ext a b; rfl
  map_add' _ _ := by ext a b; rfl
  map_smul' _ _ := by ext a b; rfl
  norm_map' f := by
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hsum : Summable fun q : α × β ↦ ‖f q‖ ^ (2 : ℝ≥0∞).toReal :=
      (memℓp_gen_iff hp2).mp (lp.memℓp f)
    obtain ⟨hrow, _⟩ := (summable_prod_of_nonneg fun _ ↦ by positivity).mp hsum
    let F : lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2 :=
      ⟨fun a ↦ ⟨fun b ↦ f (a, b), memℓp_two_curry_row α β E (lp.memℓp f) a⟩,
        memℓp_two_curry α β E (lp.memℓp f)⟩
    change ‖F‖ = ‖f‖
    refine Real.rpow_left_injOn hp2.ne' (norm_nonneg F) (norm_nonneg f) ?_
    calc
      ‖F‖ ^ (2 : ℝ≥0∞).toReal = ∑' a : α, ‖F a‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_rpow_eq_tsum hp2 F
      _ = ∑' a : α, ∑' b : β, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
        tsum_congr fun a ↦ lp.norm_rpow_eq_tsum hp2 (F a)
      _ = ∑' q : α × β, ‖f q‖ ^ (2 : ℝ≥0∞).toReal := (hsum.tsum_prod' hrow).symm
      _ = ‖f‖ ^ (2 : ℝ≥0∞).toReal := (lp.norm_rpow_eq_tsum hp2 f).symm

variable {α β 𝕜 E}

/-- Coordinate evaluation of `PaperLib.LinearIsometryEquiv.lpCurry`. -/
@[simp, grind =]
theorem lpCurry_apply (f : lp (fun _ : α × β ↦ E) 2) (a : α) (b : β) :
    lpCurry α β 𝕜 E f a b = f (a, b) := (rfl)

/-- Coordinate evaluation of `(PaperLib.LinearIsometryEquiv.lpCurry α β 𝕜 E).symm`. -/
@[simp, grind =]
theorem lpCurry_symm_apply (g : lp (fun _ : α ↦ lp (fun _ : β ↦ E) 2) 2) (q : α × β) :
    (lpCurry α β 𝕜 E).symm g q = g q.1 q.2 := (rfl)

end Curry

end PaperLib.LinearIsometryEquiv

/-! ### Right-coset decomposition of a group -/

namespace PaperLib.QuotientGroup

open _root_.QuotientGroup

variable {G : Type*} [Group G] (H : Subgroup G)

private lemma mul_inv_out_mem (g : G) :
    g * (Quotient.out (⟦g⟧ : Quotient (rightRel H)))⁻¹ ∈ H :=
  rightRel_apply.mp (Quotient.exact (Quotient.out_eq (⟦g⟧ : Quotient (rightRel H))))

private lemma mk_mul_out_eq (h : H) (q : Quotient (rightRel H)) :
    (⟦(h : G) * Quotient.out q⟧ : Quotient (rightRel H)) = q := by
  have hrel : rightRel H ((h : G) * Quotient.out q) (Quotient.out q) := by
    rw [rightRel_apply, mul_inv_rev, mul_inv_cancel_left]; exact H.inv_mem h.2
  exact (Quotient.sound hrel).trans (Quotient.out_eq q)

/-- Canonical bijection `H × Quotient (QuotientGroup.rightRel H) ≃ G` decomposing every group
element `g : G` into its right-coset component in `H` and chosen representative `Quotient.out q`. -/
noncomputable def rightCosetEquiv : H × Quotient (rightRel H) ≃ G where
  toFun p := (p.1 : G) * Quotient.out p.2
  invFun g := (⟨g * (Quotient.out (⟦g⟧ : Quotient (rightRel H)))⁻¹, mul_inv_out_mem H g⟩, ⟦g⟧)
  left_inv := fun ⟨h, q⟩ ↦ by
    have hq : (⟦(h : G) * Quotient.out q⟧ : Quotient (rightRel H)) = q := mk_mul_out_eq H h q
    ext; · dsimp only; rw [hq, mul_inv_cancel_right]
    · exact hq
  right_inv g := inv_mul_cancel_right g (Quotient.out (⟦g⟧ : Quotient (rightRel H)))

/-- Forward map of `PaperLib.QuotientGroup.rightCosetEquiv`. -/
@[simp, grind =]
theorem rightCosetEquiv_apply (p : H × Quotient (rightRel H)) :
    rightCosetEquiv H p = (p.1 : G) * Quotient.out p.2 := (rfl)

/-- Subgroup component of `(PaperLib.QuotientGroup.rightCosetEquiv H).symm g`. -/
@[simp, grind =]
theorem rightCosetEquiv_symm_fst_coe (g : G) :
    (((rightCosetEquiv H).symm g).1 : G) =
      g * (Quotient.out (⟦g⟧ : Quotient (rightRel H)))⁻¹ := (rfl)

/-- Right-coset quotient component of `(PaperLib.QuotientGroup.rightCosetEquiv H).symm g`. -/
@[simp, grind =]
theorem rightCosetEquiv_symm_snd (g : G) :
    ((rightCosetEquiv H).symm g).2 = (⟦g⟧ : Quotient (rightRel H)) := (rfl)

/-- Multiplication `(h, q) ↦ (h : G) * Quotient.out q` is a bijection from
`H × Quotient (QuotientGroup.rightRel H)` onto `G`. -/
theorem bijective_mul_out_rightRel :
    Function.Bijective (fun p : H × Quotient (rightRel H) ↦ (p.1 : G) * Quotient.out p.2) :=
  (rightCosetEquiv H).bijective

end PaperLib.QuotientGroup

/-! ### Group-algebra extension of continuous representations -/

namespace PaperLib.ContRepresentation

open _root_.ContRepresentation

section AsAlgebraHom

variable {𝕜 G E : Type*} [CommRing 𝕜] [Monoid G] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]

/-- Extension of a continuous representation `ρ : ContRepresentation 𝕜 G E` by `𝕜`-linearity to a
`𝕜`-algebra homomorphism `MonoidAlgebra 𝕜 G →ₐ[𝕜] (E →L[𝕜] E)`. -/
noncomputable def asAlgebraHom (ρ : ContRepresentation 𝕜 G E) :
    MonoidAlgebra 𝕜 G →ₐ[𝕜] (E →L[𝕜] E) :=
  MonoidAlgebra.lift 𝕜 (E →L[𝕜] E) G ρ.toMonoidHom

/-- Definitional unfolding of `PaperLib.ContRepresentation.asAlgebraHom` as `MonoidAlgebra.lift`. -/
theorem asAlgebraHom_def (ρ : ContRepresentation 𝕜 G E) :
    asAlgebraHom ρ = MonoidAlgebra.lift 𝕜 (E →L[𝕜] E) G ρ.toMonoidHom := (rfl)

/-- Evaluation of `PaperLib.ContRepresentation.asAlgebraHom` on `MonoidAlgebra.single g c`. -/
@[simp, grind =]
theorem asAlgebraHom_single (ρ : ContRepresentation 𝕜 G E) (g : G) (c : 𝕜) :
    asAlgebraHom ρ (MonoidAlgebra.single g c) = c • ρ g := by
  simp [asAlgebraHom_def, _root_.ContRepresentation.toMonoidHom_apply]

/-- Evaluation of `PaperLib.ContRepresentation.asAlgebraHom` on `MonoidAlgebra.of 𝕜 G g`. -/
@[grind =]
theorem asAlgebraHom_of (ρ : ContRepresentation 𝕜 G E) (g : G) :
    asAlgebraHom ρ (MonoidAlgebra.of 𝕜 G g) = ρ g := by simp

/-- Compatibility of `PaperLib.ContRepresentation.asAlgebraHom` with restriction along
`f : H →* G`. -/
@[simp, grind =]
theorem asAlgebraHom_restrict {H : Type*} [Monoid H] (ρ : ContRepresentation 𝕜 G E)
    (f : H →* G) (z : MonoidAlgebra 𝕜 H) :
    asAlgebraHom (ρ.restrict f) z = asAlgebraHom ρ (MonoidAlgebra.mapDomainAlgHom 𝕜 𝕜 f z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single h c => simp [_root_.ContRepresentation.restrict_apply]

end AsAlgebraHom

section IntertwiningNorm

variable {𝕜 G E F : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Any continuous linear map intertwining two continuous representations at every monoid element
also intertwines their `MonoidAlgebra` extensions. -/
theorem intertwining_asAlgebraHom_of_forall {π : ContRepresentation 𝕜 G E}
    {σ : ContRepresentation 𝕜 G F} (T : E →L[𝕜] F) (hT : ∀ g v, T (π g v) = σ g (T v))
    (z : MonoidAlgebra 𝕜 G) (v : E) :
    T (asAlgebraHom π z v) = asAlgebraHom σ z (T v) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g c => simp [hT g v]

/-- If a linear isometric equivalence `e : E ≃ₗᵢ[𝕜] F` intertwines two continuous linear maps
`A : E →L[𝕜] E` and `B : F →L[𝕜] F`, then `‖B‖ = ‖A‖`. -/
theorem opNorm_eq_of_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) {A : E →L[𝕜] E} {B : F →L[𝕜] F}
    (h : ∀ v, e (A v) = B (e v)) : ‖B‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine B.opNorm_le_bound (norm_nonneg A) fun w ↦ ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← h v, e.norm_map, e.norm_map]; exact A.le_opNorm v
  · refine A.opNorm_le_bound (norm_nonneg B) fun v ↦ ?_
    rw [← e.norm_map (A v), h v, ← e.norm_map v]; exact B.le_opNorm (e v)

/-- If a linear isometric equivalence `e : E ≃ₗᵢ[𝕜] F` intertwines `π` and `σ`, then `π` and `σ`
assign the exact same operator norm to every element of `MonoidAlgebra 𝕜 G`. -/
theorem norm_asAlgebraHom_eq_of_linearIsometryEquiv {π : ContRepresentation 𝕜 G E}
    {σ : ContRepresentation 𝕜 G F} (e : E ≃ₗᵢ[𝕜] F) (he : ∀ g v, e (π g v) = σ g (e v))
    (z : MonoidAlgebra 𝕜 G) :
    ‖asAlgebraHom σ z‖ = ‖asAlgebraHom π z‖ :=
  opNorm_eq_of_linearIsometryEquiv e
    (intertwining_asAlgebraHom_of_forall e.toLinearIsometry.toContinuousLinearMap he z)

end IntertwiningNorm

/-! ### Discrete left regular representation and bridge to counting-measure `Lp` -/

section DiscreteLeftRegular

variable (𝕜 G : Type*) [RCLike 𝕜] [Group G]

/-- The discrete left regular representation of a group `G` on `lp (fun _ : G ↦ 𝕜) 2`, acting by
`(discreteLeftRegular 𝕜 G g f) x = f (g⁻¹ * x)` with no measurable-space assumption on `G`. -/
noncomputable def discreteLeftRegular : ContRepresentation 𝕜 G (lp (fun _ : G ↦ 𝕜) 2) :=
  .ofMonoidHom
    { toFun g :=
        (_root_.LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 (Equiv.mulLeft g)).toContinuousLinearEquiv
      map_one' := ContinuousLinearMap.ext fun f ↦ by
        ext x
        rw [ContinuousLinearEquiv.coe_coe,
          _root_.LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          _root_.LinearIsometryEquiv.lpCongrLeft_apply]
        simp
      map_mul' g₁ g₂ := ContinuousLinearMap.ext fun f ↦ by
        ext x
        simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe,
          _root_.LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          _root_.LinearIsometryEquiv.lpCongrLeft_apply,
          Equiv.mulLeft_symm_apply, mul_inv_rev, mul_assoc] }

/-- Definitional unfolding of `PaperLib.ContRepresentation.discreteLeftRegular` via
`LinearIsometryEquiv.lpCongrLeft`. -/
theorem discreteLeftRegular_def (g : G) :
    discreteLeftRegular 𝕜 G g =
      ((_root_.LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 (Equiv.mulLeft g)).toContinuousLinearEquiv :
        lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2) := (rfl)

/-- Pointwise evaluation of `PaperLib.ContRepresentation.discreteLeftRegular` at `x : G`. -/
@[simp, grind =]
theorem discreteLeftRegular_apply (g : G) (f : lp (fun _ : G ↦ 𝕜) 2) (x : G) :
    discreteLeftRegular 𝕜 G g f x = f (g⁻¹ * x) := by
  simp [discreteLeftRegular_def]

/-- Action of `PaperLib.ContRepresentation.discreteLeftRegular` on `lp.single 2 x c`. -/
@[simp, grind =]
theorem discreteLeftRegular_single [DecidableEq G] (g x : G) (c : 𝕜) :
    discreteLeftRegular 𝕜 G g (lp.single 2 x c) = lp.single 2 (g * x) c := by
  ext y; simp [discreteLeftRegular_apply, lp.single_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul]

/-- Every action operator of `PaperLib.ContRepresentation.discreteLeftRegular` preserves norms. -/
@[simp, grind =]
theorem norm_discreteLeftRegular_apply (g : G) (f : lp (fun _ : G ↦ 𝕜) 2) :
    ‖discreteLeftRegular 𝕜 G g f‖ = ‖f‖ :=
  (_root_.LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 (Equiv.mulLeft g)).norm_map f

/-- The discrete left regular representation of `G` on `lp (fun _ : G ↦ 𝕜) 2` is unitary. -/
theorem isUnitary_discreteLeftRegular : (discreteLeftRegular 𝕜 G).IsUnitary :=
  (isUnitary_iff_norm_map _).mpr (norm_discreteLeftRegular_apply 𝕜 G)

end DiscreteLeftRegular

section CountBridge

variable {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α] [DiscreteMeasurableSpace α]

private lemma eLpNorm_two_count_eq_tsum (f : α → 𝕜) :
    eLpNorm f 2 (Measure.count : Measure α) =
      (∑' x : α, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
  have hm : AEStronglyMeasurable f (Measure.count : Measure α) :=
    Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    lintegral_count' Measurable.of_discrete]

private lemma eLpNorm_two_count_lp (f : lp (fun _ : α ↦ 𝕜) 2) :
    eLpNorm (⇑f) 2 (Measure.count : Measure α) = ‖f‖ₑ := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hsum : Summable fun x : α ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal :=
    (memℓp_gen_iff hp2).mp (lp.memℓp f)
  rw [eLpNorm_two_count_eq_tsum, ← ofReal_norm, lp.norm_eq_tsum_rpow hp2,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp2.le]

private lemma memLp_two_count_of_lp (f : lp (fun _ : α ↦ 𝕜) 2) :
    MemLp (⇑f) 2 (Measure.count : Measure α) := by
  rw [memLp_iff, eLpNorm_two_count_lp]; exact eNorm_lt_top

private noncomputable def lpToCountL2Fun (f : lp (fun _ : α ↦ 𝕜) 2) :
    Lp 𝕜 2 (Measure.count : Measure α) := (memLp_two_count_of_lp f).toLp (⇑f)

private lemma norm_lpToCountL2Fun (f : lp (fun _ : α ↦ 𝕜) 2) : ‖lpToCountL2Fun f‖ = ‖f‖ := by
  rw [lpToCountL2Fun, Lp.norm_toLp, eLpNorm_two_count_lp, toReal_eNorm]

private lemma memℓp_two_of_lp_count (g : Lp 𝕜 2 (Measure.count : Measure α)) : Memℓp (⇑g) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hlt : (∑' x : α, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) < ∞ := by
    rw [← eLpNorm_two_count_eq_tsum]; exact Lp.eLpNorm_lt_top g
  have hne : (∑' x : α, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp2)).mp hlt).ne
  have hterm : (fun x : α ↦ ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal) =
      fun x : α ↦ ((‖g x‖₊ ^ (2 : ℝ≥0∞).toReal : NNReal) : ℝ≥0∞) := by
    funext x; rw [ENNReal.coe_rpow_of_nonneg _ hp2.le, eNorm_eq_nnNorm]
  rw [hterm, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at hne
  exact memℓp_gen (hne.congr fun x ↦ by simp)

/-- Linear isometric equivalence identifying `lp (fun _ : α ↦ 𝕜) 2` with the counting-measure
Lebesgue space `MeasureTheory.Lp 𝕜 2 MeasureTheory.Measure.count` on any discrete measurable
space `α`. -/
noncomputable def lpEquivCountL2 :
    lp (fun _ : α ↦ 𝕜) 2 ≃ₗᵢ[𝕜] Lp 𝕜 2 (Measure.count : Measure α) where
  toFun := lpToCountL2Fun
  invFun g := ⟨⇑g, memℓp_two_of_lp_count g⟩
  left_inv f := by
    ext x; exact Measure.ae_count_iff.mp (MemLp.coeFn_toLp (memLp_two_count_of_lp f)) x
  right_inv g := Lp.ext (MemLp.coeFn_toLp (memLp_two_count_of_lp ⟨⇑g, memℓp_two_of_lp_count g⟩))
  map_add' _ _ := Lp.ext <| (MemLp.coeFn_toLp _).trans
    ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm
  map_smul' c _ := Lp.ext <| (MemLp.coeFn_toLp _).trans
    ((Lp.coeFn_smul _ _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm
  norm_map' := norm_lpToCountL2Fun

/-- Pointwise evaluation of `PaperLib.ContRepresentation.lpEquivCountL2 f`. -/
@[simp, grind =]
theorem coe_lpEquivCountL2 (f : lp (fun _ : α ↦ 𝕜) 2) (x : α) :
    (lpEquivCountL2 f : α → 𝕜) x = f x :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp (memLp_two_count_of_lp f)) x

/-- Pointwise evaluation of `PaperLib.ContRepresentation.lpEquivCountL2.symm g`. -/
@[simp, grind =]
theorem lpEquivCountL2_symm_apply (g : Lp 𝕜 2 (Measure.count : Measure α)) (x : α) :
    lpEquivCountL2.symm g x = (g : α → 𝕜) x := (rfl)

end CountBridge

section CountLeftRegular

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- `PaperLib.ContRepresentation.lpEquivCountL2` intertwines `discreteLeftRegular 𝕜 G` with
`(MeasureTheory.Measure.count : MeasureTheory.Measure G).leftRegular 𝕜 𝕜 2`. -/
@[simp, grind =]
theorem lpEquivCountL2_discreteLeftRegular (g : G) (f : lp (fun _ : G ↦ 𝕜) 2) :
    lpEquivCountL2 (discreteLeftRegular 𝕜 G g f) =
      (Measure.count : Measure G).leftRegular 𝕜 𝕜 2 g (lpEquivCountL2 f) := by
  apply Lp.ext
  refine Measure.ae_count_iff.mpr fun x ↦ ?_
  have hrhs : ((Measure.count : Measure G).leftRegular 𝕜 𝕜 2 g (lpEquivCountL2 f) : G → 𝕜) x =
      (lpEquivCountL2 f : G → 𝕜) (g⁻¹ * x) :=
    Measure.ae_count_iff.mp
      (Measure.coeFn_leftRegular (𝕜 := 𝕜) (E := 𝕜) Measure.count 2 g (lpEquivCountL2 f)) x
  rw [coe_lpEquivCountL2, discreteLeftRegular_apply, hrhs, coe_lpEquivCountL2]

/-- `PaperLib.ContRepresentation.lpEquivCountL2` intertwines the `MonoidAlgebra` extensions of
`discreteLeftRegular 𝕜 G` and `Measure.count.leftRegular 𝕜 𝕜 2`. -/
@[simp, grind =]
theorem lpEquivCountL2_asAlgebraHom_discreteLeftRegular (z : MonoidAlgebra 𝕜 G)
    (f : lp (fun _ : G ↦ 𝕜) 2) :
    lpEquivCountL2 (asAlgebraHom (discreteLeftRegular 𝕜 G) z f) =
      asAlgebraHom ((Measure.count : Measure G).leftRegular 𝕜 𝕜 2) z (lpEquivCountL2 f) :=
  intertwining_asAlgebraHom_of_forall lpEquivCountL2.toLinearIsometry.toContinuousLinearMap
    lpEquivCountL2_discreteLeftRegular z f

/-- On a group with discrete measurable space, the `MonoidAlgebra` operator norm in
`(MeasureTheory.Measure.count : MeasureTheory.Measure G).leftRegular 𝕜 𝕜 2` agrees with that in
`PaperLib.ContRepresentation.discreteLeftRegular 𝕜 G`. -/
theorem norm_asAlgebraHom_count_leftRegular_eq (z : MonoidAlgebra 𝕜 G) :
    ‖asAlgebraHom ((Measure.count : Measure G).leftRegular 𝕜 𝕜 2) z‖ =
      ‖asAlgebraHom (discreteLeftRegular 𝕜 G) z‖ :=
  norm_asAlgebraHom_eq_of_linearIsometryEquiv lpEquivCountL2 lpEquivCountL2_discreteLeftRegular z

end CountLeftRegular

/-! ### Right-coset Hilbert direct-sum decomposition (`prop:lrs-l2-coset-decomposition`) -/

section RightCosetDecomposition

variable {𝕜 G R : Type*} [RCLike 𝕜] [Group G]

/-- Right-coset Hilbert direct-sum decomposition of `lp (fun _ : G ↦ 𝕜) 2` associated to a
subgroup `H ≤ G` and any right-coset transversal `r : R → G` for which
`(h, q) ↦ (h : G) * r q` is bijective (`H × R ≃ G`). -/
noncomputable def l2RightCosetEquivOfBijective {H : Subgroup G} {r : R → G}
    (hr : Function.Bijective fun p : H × R ↦ (p.1 : G) * r p.2) :
    lp (fun _ : G ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : R ↦ lp (fun _ : H ↦ 𝕜) 2) 2 :=
  (_root_.LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜
    ((Equiv.prodComm R H).trans (Equiv.ofBijective _ hr)).symm).trans
    (LinearIsometryEquiv.lpCurry R H 𝕜 𝕜)

/-- Coordinate evaluation of `PaperLib.ContRepresentation.l2RightCosetEquivOfBijective`. -/
@[simp, grind =]
theorem l2RightCosetEquivOfBijective_apply {H : Subgroup G} {r : R → G}
    (hr : Function.Bijective fun p : H × R ↦ (p.1 : G) * r p.2)
    (f : lp (fun _ : G ↦ 𝕜) 2) (q : R) (h : H) :
    l2RightCosetEquivOfBijective hr f q h = f ((h : G) * r q) := by
  simp [l2RightCosetEquivOfBijective]

/-- Evaluating the inverse of `l2RightCosetEquivOfBijective` at `(h : G) * r q` recovers `F q h`. -/
theorem l2RightCosetEquivOfBijective_symm_apply_mul {H : Subgroup G} {r : R → G}
    (hr : Function.Bijective fun p : H × R ↦ (p.1 : G) * r p.2)
    (F : lp (fun _ : R ↦ lp (fun _ : H ↦ 𝕜) 2) 2) (q : R) (h : H) :
    (l2RightCosetEquivOfBijective hr).symm F ((h : G) * r q) = F q h := by
  have hsymm : (l2RightCosetEquivOfBijective hr ((l2RightCosetEquivOfBijective hr).symm F)) q h =
      F q h := by simp
  rwa [l2RightCosetEquivOfBijective_apply] at hsymm

/-- For any bijective right-coset transversal `r : R → G`, `l2RightCosetEquivOfBijective`
intertwines left translation by `h₀ : H` on `lp (fun _ : G ↦ 𝕜) 2` with the diagonal ampliation
`lp.ampliation R 2 (discreteLeftRegular 𝕜 H h₀)`. -/
@[simp, grind =]
theorem l2RightCosetEquivOfBijective_discreteLeftRegular {H : Subgroup G} {r : R → G}
    (hr : Function.Bijective fun p : H × R ↦ (p.1 : G) * r p.2)
    (h₀ : H) (f : lp (fun _ : G ↦ 𝕜) 2) :
    l2RightCosetEquivOfBijective hr (discreteLeftRegular 𝕜 G (h₀ : G) f) =
      lp.ampliation R 2 (discreteLeftRegular 𝕜 H h₀) (l2RightCosetEquivOfBijective hr f) := by
  ext q h
  simp only [l2RightCosetEquivOfBijective_apply, discreteLeftRegular_apply,
    lp.ampliation_apply_apply, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

/-- Coordinatewise intertwining identity for `l2RightCosetEquivOfBijective` at `q : R`. -/
theorem l2RightCosetEquivOfBijective_discreteLeftRegular_apply {H : Subgroup G} {r : R → G}
    (hr : Function.Bijective fun p : H × R ↦ (p.1 : G) * r p.2)
    (h₀ : H) (f : lp (fun _ : G ↦ 𝕜) 2) (q : R) :
    l2RightCosetEquivOfBijective hr (discreteLeftRegular 𝕜 G (h₀ : G) f) q =
      discreteLeftRegular 𝕜 H h₀ (l2RightCosetEquivOfBijective hr f q) := by
  rw [l2RightCosetEquivOfBijective_discreteLeftRegular, lp.ampliation_apply_apply]

/-- Extending by `𝕜`-linearity, `l2RightCosetEquivOfBijective` intertwines the group-algebra action
of `MonoidAlgebra 𝕜 H` (via `H.subtype`) on `lp (fun _ : G ↦ 𝕜) 2` with `lp.ampliation R 2` of
`asAlgebraHom (discreteLeftRegular 𝕜 H)`. -/
theorem l2RightCosetEquivOfBijective_asAlgebraHom_subgroup {H : Subgroup G} {r : R → G}
    (hr : Function.Bijective fun p : H × R ↦ (p.1 : G) * r p.2)
    (z : MonoidAlgebra 𝕜 H) (f : lp (fun _ : G ↦ 𝕜) 2) :
    l2RightCosetEquivOfBijective hr
        (asAlgebraHom (discreteLeftRegular 𝕜 G)
          (MonoidAlgebra.mapDomainAlgHom 𝕜 𝕜 H.subtype z) f) =
      lp.ampliation R 2 (asAlgebraHom (discreteLeftRegular 𝕜 H) z)
        (l2RightCosetEquivOfBijective hr f) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | single h₀ c => simp [l2RightCosetEquivOfBijective_discreteLeftRegular]

/-- Canonical right-coset Hilbert direct-sum decomposition of `lp (fun _ : G ↦ 𝕜) 2` over
`Quotient (QuotientGroup.rightRel H)` using `Quotient.out` representatives:
`(l2RightCosetEquiv H f r) h = f ((h : G) * Quotient.out r)`. -/
noncomputable def l2RightCosetEquiv (H : Subgroup G) :
    lp (fun _ : G ↦ 𝕜) 2 ≃ₗᵢ[𝕜]
      lp (fun _ : Quotient (_root_.QuotientGroup.rightRel H) ↦ lp (fun _ : H ↦ 𝕜) 2) 2 :=
  l2RightCosetEquivOfBijective (QuotientGroup.bijective_mul_out_rightRel H)

/-- Definitional unfolding of `PaperLib.ContRepresentation.l2RightCosetEquiv`. -/
theorem l2RightCosetEquiv_def (H : Subgroup G) :
    l2RightCosetEquiv (𝕜 := 𝕜) H =
      l2RightCosetEquivOfBijective (QuotientGroup.bijective_mul_out_rightRel H) := (rfl)

/-- Coordinate evaluation of `PaperLib.ContRepresentation.l2RightCosetEquiv`. -/
@[simp, grind =]
theorem l2RightCosetEquiv_apply (H : Subgroup G) (f : lp (fun _ : G ↦ 𝕜) 2)
    (r : Quotient (_root_.QuotientGroup.rightRel H)) (h : H) :
    l2RightCosetEquiv H f r h = f ((h : G) * Quotient.out r) :=
  l2RightCosetEquivOfBijective_apply (QuotientGroup.bijective_mul_out_rightRel H) f r h

/-- Evaluating the inverse of `l2RightCosetEquiv H` at `(h : G) * Quotient.out r` gives `F r h`. -/
theorem l2RightCosetEquiv_symm_apply_mul_out (H : Subgroup G)
    (F : lp (fun _ : Quotient (_root_.QuotientGroup.rightRel H) ↦ lp (fun _ : H ↦ 𝕜) 2) 2)
    (r : Quotient (_root_.QuotientGroup.rightRel H)) (h : H) :
    (l2RightCosetEquiv H).symm F ((h : G) * Quotient.out r) = F r h :=
  l2RightCosetEquivOfBijective_symm_apply_mul (QuotientGroup.bijective_mul_out_rightRel H) F r h

/-- `PaperLib.ContRepresentation.l2RightCosetEquiv` intertwines left translation by `h₀ : H` on
`lp (fun _ : G ↦ 𝕜) 2` with `lp.ampliation (Quotient (QuotientGroup.rightRel H)) 2` of
`discreteLeftRegular 𝕜 H h₀`. -/
@[simp, grind =]
theorem l2RightCosetEquiv_discreteLeftRegular (H : Subgroup G) (h₀ : H)
    (f : lp (fun _ : G ↦ 𝕜) 2) :
    l2RightCosetEquiv H (discreteLeftRegular 𝕜 G (h₀ : G) f) =
      lp.ampliation (Quotient (_root_.QuotientGroup.rightRel H)) 2
        (discreteLeftRegular 𝕜 H h₀) (l2RightCosetEquiv H f) :=
  l2RightCosetEquivOfBijective_discreteLeftRegular (QuotientGroup.bijective_mul_out_rightRel H) h₀ f

/-- Coordinatewise intertwining identity for `PaperLib.ContRepresentation.l2RightCosetEquiv`. -/
theorem l2RightCosetEquiv_discreteLeftRegular_apply (H : Subgroup G) (h₀ : H)
    (f : lp (fun _ : G ↦ 𝕜) 2) (r : Quotient (_root_.QuotientGroup.rightRel H)) :
    l2RightCosetEquiv H (discreteLeftRegular 𝕜 G (h₀ : G) f) r =
      discreteLeftRegular 𝕜 H h₀ (l2RightCosetEquiv H f r) :=
  l2RightCosetEquivOfBijective_discreteLeftRegular_apply
    (QuotientGroup.bijective_mul_out_rightRel H) h₀ f r

/-- `PaperLib.ContRepresentation.l2RightCosetEquiv` intertwines the `MonoidAlgebra 𝕜 H` action
induced by `H.subtype` on `lp (fun _ : G ↦ 𝕜) 2` with the ampliation of
`asAlgebraHom (discreteLeftRegular 𝕜 H)` across right cosets. -/
theorem l2RightCosetEquiv_asAlgebraHom_subgroup (H : Subgroup G) (z : MonoidAlgebra 𝕜 H)
    (f : lp (fun _ : G ↦ 𝕜) 2) :
    l2RightCosetEquiv H
        (asAlgebraHom (discreteLeftRegular 𝕜 G)
          (MonoidAlgebra.mapDomainAlgHom 𝕜 𝕜 H.subtype z) f) =
      lp.ampliation (Quotient (_root_.QuotientGroup.rightRel H)) 2
        (asAlgebraHom (discreteLeftRegular 𝕜 H) z) (l2RightCosetEquiv H f) :=
  l2RightCosetEquivOfBijective_asAlgebraHom_subgroup
    (QuotientGroup.bijective_mul_out_rightRel H) z f

end RightCosetDecomposition

/-! ### Subgroup and injective-homomorphism norm equality (`thm:csp-left-regular-subgroup-norm`) -/

section SubgroupNorm

variable {𝕜 H G : Type*} [RCLike 𝕜] [Group H] [Group G]

/-- **Subgroup isometric norm equality for discrete left regular representations**: for any subgroup
`K ≤ G` and any `z : MonoidAlgebra 𝕜 K`, the operator norm of `z` acting on `lp (fun _ : G ↦ 𝕜) 2`
equals its operator norm acting on `lp (fun _ : K ↦ 𝕜) 2`. -/
theorem norm_discreteLeftRegular_asAlgebraHom_subgroup (K : Subgroup G) (z : MonoidAlgebra 𝕜 K) :
    ‖asAlgebraHom (discreteLeftRegular 𝕜 G) (MonoidAlgebra.mapDomainAlgHom 𝕜 𝕜 K.subtype z)‖ =
      ‖asAlgebraHom (discreteLeftRegular 𝕜 K) z‖ := by
  have : Nonempty (Quotient (_root_.QuotientGroup.rightRel K)) := ⟨⟦1⟧⟩
  have hnorm := opNorm_eq_of_linearIsometryEquiv (l2RightCosetEquiv (𝕜 := 𝕜) K)
    (l2RightCosetEquiv_asAlgebraHom_subgroup (𝕜 := 𝕜) K z)
  rw [← hnorm, lp.norm_ampliation]

/-- Any multiplicative equivalence `φ : H ≃* G` preserves the operator norm of `MonoidAlgebra`
elements in the discrete left regular representation. -/
theorem norm_discreteLeftRegular_asAlgebraHom_mapDomain_mulEquiv (φ : H ≃* G)
    (z : MonoidAlgebra 𝕜 H) :
    ‖asAlgebraHom (discreteLeftRegular 𝕜 G)
        (MonoidAlgebra.mapDomainAlgHom 𝕜 𝕜 φ.toMonoidHom z)‖ =
      ‖asAlgebraHom (discreteLeftRegular 𝕜 H) z‖ := by
  let e : lp (fun _ : H ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) 2 :=
    _root_.LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 φ.toEquiv
  have he : ∀ (h : H) (f : lp (fun _ : H ↦ 𝕜) 2),
      e (discreteLeftRegular 𝕜 H h f) =
        (discreteLeftRegular 𝕜 G).restrict φ.toMonoidHom h (e f) := fun h f ↦ by
    ext g
    simp only [e, _root_.LinearIsometryEquiv.lpCongrLeft_apply, discreteLeftRegular_apply,
      restrict_apply_apply]
    exact congrArg (f : H → 𝕜) (by simp)
  rw [← asAlgebraHom_restrict (ρ := discreteLeftRegular 𝕜 G) φ.toMonoidHom z]
  exact norm_asAlgebraHom_eq_of_linearIsometryEquiv
    (π := discreteLeftRegular 𝕜 H)
    (σ := (discreteLeftRegular 𝕜 G).restrict φ.toMonoidHom) e he z

/-- **Injective-homomorphism isometric norm equality**: for any injective group homomorphism
`ι : H →* G` and any `z : MonoidAlgebra 𝕜 H`, pushing `z` forward along `ι` preserves its operator
norm in the discrete left regular representation. -/
theorem norm_discreteLeftRegular_asAlgebraHom_mapDomain_of_injective {ι : H →* G}
    (hι : Function.Injective ι) (z : MonoidAlgebra 𝕜 H) :
    ‖asAlgebraHom (discreteLeftRegular 𝕜 G) (MonoidAlgebra.mapDomainAlgHom 𝕜 𝕜 ι z)‖ =
      ‖asAlgebraHom (discreteLeftRegular 𝕜 H) z‖ := by
  have hinj : Function.Injective ι.rangeRestrict := fun x y hxy ↦ hι (congrArg Subtype.val hxy)
  let φ : H ≃* ι.range := MulEquiv.ofBijective ι.rangeRestrict ⟨hinj, ι.rangeRestrict_surjective⟩
  have hcomp : ι = ι.range.subtype.comp φ.toMonoidHom := by ext h; rfl
  rw [hcomp, MonoidAlgebra.mapDomainAlgHom_comp, AlgHom.comp_apply,
    norm_discreteLeftRegular_asAlgebraHom_subgroup ι.range,
    norm_discreteLeftRegular_asAlgebraHom_mapDomain_mulEquiv φ]

end SubgroupNorm

section CountSubgroupNorm

variable {𝕜 H G : Type*} [RCLike 𝕜] [Group H] [Group G]
  [MeasurableSpace H] [DiscreteMeasurableSpace H]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Injective-homomorphism operator-norm equality for the counting-measure left regular
representation on groups with discrete measurable spaces. -/
theorem norm_count_leftRegular_asAlgebraHom_mapDomain_of_injective {ι : H →* G}
    (hι : Function.Injective ι) (z : MonoidAlgebra 𝕜 H) :
    ‖asAlgebraHom ((Measure.count : Measure G).leftRegular 𝕜 𝕜 2)
        (MonoidAlgebra.mapDomainAlgHom 𝕜 𝕜 ι z)‖ =
      ‖asAlgebraHom ((Measure.count : Measure H).leftRegular 𝕜 𝕜 2) z‖ := by
  rw [norm_asAlgebraHom_count_leftRegular_eq, norm_asAlgebraHom_count_leftRegular_eq,
    norm_discreteLeftRegular_asAlgebraHom_mapDomain_of_injective hι]

end CountSubgroupNorm

end PaperLib.ContRepresentation

/-! ### Kesten's operator-norm bound on `FreeGroup (Fin 2)` (`lem:csp-free-group-kesten-bound`) -/

namespace PaperLib.FreeGroup

open _root_.FreeGroup

/-- Kesten's symmetric sum `a + a⁻¹ + b + b⁻¹` of the two free generators and their inverses in the
complex group algebra `MonoidAlgebra ℂ (FreeGroup (Fin 2))`. -/
noncomputable def kestenSum : MonoidAlgebra ℂ (FreeGroup (Fin 2)) :=
  MonoidAlgebra.of ℂ _ (.of 0) + MonoidAlgebra.of ℂ _ (.of 0)⁻¹ +
    MonoidAlgebra.of ℂ _ (.of 1) + MonoidAlgebra.of ℂ _ (.of 1)⁻¹

/-- Definitional unfolding of `PaperLib.FreeGroup.kestenSum`. -/
theorem kestenSum_def : kestenSum =
    MonoidAlgebra.of ℂ _ (.of 0) + MonoidAlgebra.of ℂ _ (.of 0)⁻¹ +
      MonoidAlgebra.of ℂ _ (.of 1) + MonoidAlgebra.of ℂ _ (.of 1)⁻¹ := (rfl)

/-- Pushing `PaperLib.FreeGroup.kestenSum` along `φ : FreeGroup (Fin 2) →* G` yields the
corresponding symmetric sum of the images of the two generators and their inverses. -/
@[grind =]
theorem mapDomainAlgHom_kestenSum {G : Type*} [Group G] (φ : FreeGroup (Fin 2) →* G) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ kestenSum =
      MonoidAlgebra.of ℂ G (φ (.of 0)) + MonoidAlgebra.of ℂ G (φ (.of 0))⁻¹ +
        MonoidAlgebra.of ℂ G (φ (.of 1)) + MonoidAlgebra.of ℂ G (φ (.of 1))⁻¹ := by
  rw [kestenSum_def]
  simp only [_root_.map_add, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomain_single, _root_.map_inv]

/-- Evaluating `ContRepresentation.asAlgebraHom ρ` at `PaperLib.FreeGroup.kestenSum` produces the
sum of the four signed generator operators. -/
@[simp, grind =]
theorem asAlgebraHom_kestenSum {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E]
    (ρ : ContRepresentation ℂ (FreeGroup (Fin 2)) E) :
    ContRepresentation.asAlgebraHom ρ kestenSum =
      ρ (.of 0) + ρ (.of 0)⁻¹ + ρ (.of 1) + ρ (.of 1)⁻¹ := by
  simp [kestenSum_def]

section KestenBound

private def signedGen (p : Fin 2 × Bool) : FreeGroup (Fin 2) := _root_.FreeGroup.mk [p]

private lemma inv_signedGen (p : Fin 2 × Bool) : (signedGen p)⁻¹ = signedGen (p.1, !p.2) := rfl

private lemma asAlgebraHom_kestenSum_eq_sum {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E]
    (ρ : ContRepresentation ℂ (FreeGroup (Fin 2)) E) :
    ContRepresentation.asAlgebraHom ρ kestenSum = ∑ p : Fin 2 × Bool, ρ (signedGen p) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fintype.sum_bool, asAlgebraHom_kestenSum]
  change _ = ρ (.of 0) + ρ (.of 0)⁻¹ + (ρ (.of 1) + ρ (.of 1)⁻¹); abel

private lemma head_toWord_iff_inv_mul_head_ne (x : FreeGroup (Fin 2)) (p : Fin 2 × Bool) :
    x.toWord.head? = some p ↔ ((signedGen p)⁻¹ * x).toWord.head? ≠ some (p.1, !p.2) := by
  rcases p with ⟨i, d⟩; rw [inv_signedGen]
  have hmul : (signedGen (i, !d) * x).toWord =
      if x.toWord.head? = some (i, d) then x.toWord.tail else (i, !d) :: x.toWord := by
    simpa only [signedGen, Bool.not_not] using _root_.FreeGroup.toWord_mk_mul_eq i (!d) x
  rw [hmul]; split_ifs with h
  · refine ⟨fun _ hbad ↦ ?_, fun _ ↦ h⟩
    cases hL : x.toWord with
    | nil => simp [hL] at h
    | cons hd tl =>
      have hhd : hd = (i, d) := by simpa [hL] using h
      cases tl with
      | nil => simp [hL] at hbad
      | cons hd2 tl2 =>
        have hhd2 : hd2 = (i, !d) := by simpa [hL] using hbad
        exact _root_.FreeGroup.reduce.not (L₁ := x.toWord) (L₂ := []) (L₃ := tl2)
          (by rw [_root_.FreeGroup.reduce_toWord, hL, hhd, hhd2, List.nil_append])
  · simp [h]

private noncomputable def treeWeight (x : FreeGroup (Fin 2)) (p : Fin 2 × Bool) : ℝ :=
  if x.toWord.head? = some p then Real.sqrt 3 / 2 else 1 / (2 * Real.sqrt 3)

private lemma mul_le_treeWeight_sq (x : FreeGroup (Fin 2)) (p : Fin 2 × Bool) (u v : ℝ) :
    u * v ≤ treeWeight x p * u ^ 2 + treeWeight ((signedGen p)⁻¹ * x) (p.1, !p.2) * v ^ 2 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hamgm (a b : ℝ) : a * b ≤ (Real.sqrt 3 / 2) * a ^ 2 + (1 / (2 * Real.sqrt 3)) * b ^ 2 := by
    have hdiff : (Real.sqrt 3 / 2) * a ^ 2 + (1 / (2 * Real.sqrt 3)) * b ^ 2 - a * b =
        (Real.sqrt 3 * a - b) ^ 2 / (2 * Real.sqrt 3) := by field_simp [hs3.ne']; nlinarith [hsq]
    have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 3 := by positivity
    linarith [div_nonneg (sq_nonneg (Real.sqrt 3 * a - b)) hpos]
  have hiff := head_toWord_iff_inv_mul_head_ne x p
  by_cases h : x.toWord.head? = some p
  · simp only [treeWeight, h, hiff.mp h, ↓reduceIte]; exact hamgm u v
  · simp only [treeWeight, h, Classical.not_not.mp (mt hiff.mpr h), ↓reduceIte]
    linarith [hamgm v u]

private lemma sum_treeWeight_le (x : FreeGroup (Fin 2)) :
    (∑ p : Fin 2 × Bool, treeWeight x p) ≤ Real.sqrt 3 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  cases hhead : x.toWord.head? with
  | none =>
    have : (∑ p : Fin 2 × Bool, treeWeight x p) = 4 * (1 / (2 * Real.sqrt 3)) := by
      simp [treeWeight, hhead]
    have : Real.sqrt 3 - 4 * (1 / (2 * Real.sqrt 3)) = 1 / Real.sqrt 3 := by
      field_simp [hs3.ne']; nlinarith [hsq]
    linarith [div_nonneg zero_le_one hs3.le]
  | some p₀ =>
    have hsplit : (∑ p : Fin 2 × Bool, treeWeight x p) =
        Real.sqrt 3 / 2 + 3 * (1 / (2 * Real.sqrt 3)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hcard : (Finset.univ.erase p₀).card = 3 := by simp [Finset.card_erase_of_mem]
      have herase : ∑ p ∈ Finset.univ.erase p₀, treeWeight x p =
          ∑ _p ∈ Finset.univ.erase p₀, (1 / (2 * Real.sqrt 3)) :=
        Finset.sum_congr rfl fun p hp ↦ by
          simp [treeWeight, hhead, (Finset.ne_of_mem_erase hp).symm]
      rw [herase, Finset.sum_const, hcard, nsmul_eq_mul]; simp [treeWeight, hhead]
    have heq : Real.sqrt 3 / 2 + 3 * (1 / (2 * Real.sqrt 3)) = Real.sqrt 3 := by
      field_simp [hs3.ne']; nlinarith [hsq]
    linarith

/-- Polarized matrix-coefficient bound for `PaperLib.FreeGroup.kestenSum`: for all `η, ξ` in
`lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2`,
`‖⟪η, Q ξ⟫_ℂ‖ ≤ Real.sqrt 3 * ‖η‖ ^ 2 + Real.sqrt 3 * ‖ξ‖ ^ 2`. -/
theorem norm_inner_discreteLeftRegular_kestenSum_le
    (η ξ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) :
    ‖⟪η, ContRepresentation.asAlgebraHom
        (ContRepresentation.discreteLeftRegular ℂ (FreeGroup (Fin 2))) kestenSum ξ⟫_ℂ‖ ≤
      Real.sqrt 3 * ‖η‖ ^ 2 + Real.sqrt 3 * ‖ξ‖ ^ 2 := by
  set ρ := ContRepresentation.discreteLeftRegular ℂ (FreeGroup (Fin 2)) with hρ_def
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hη_sum : Summable fun x : FreeGroup (Fin 2) ↦ ‖η x‖ ^ 2 := by
    simpa using (memℓp_gen_iff hp2).mp (lp.memℓp η)
  have hξ_sum : Summable fun x : FreeGroup (Fin 2) ↦ ‖ξ x‖ ^ 2 := by
    simpa using (memℓp_gen_iff hp2).mp (lp.memℓp ξ)
  have hη_tsum : ∑' x : FreeGroup (Fin 2), ‖η x‖ ^ 2 = ‖η‖ ^ 2 := by
    simpa using (lp.norm_rpow_eq_tsum hp2 η).symm
  have hξ_tsum : ∑' x : FreeGroup (Fin 2), ‖ξ x‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa using (lp.norm_rpow_eq_tsum hp2 ξ).symm
  have hBdd (x : FreeGroup (Fin 2)) (p : Fin 2 × Bool) :
      0 ≤ treeWeight x p ∧ treeWeight x p ≤ Real.sqrt 3 := by
    dsimp only [treeWeight]; split_ifs
    · exact ⟨by positivity, by linarith [Real.sqrt_nonneg 3]⟩
    · refine ⟨by positivity, (div_le_one_of_le₀ ?_ (by positivity)).trans (by simp)⟩
      linarith [Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 3), Real.sqrt_one]
  have hw_sum (v : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) (p : Fin 2 × Bool) :
      Summable fun x : FreeGroup (Fin 2) ↦ treeWeight x p * ‖v x‖ ^ 2 := by
    have hv : Summable fun x : FreeGroup (Fin 2) ↦ ‖v x‖ ^ 2 := by
      simpa using (memℓp_gen_iff hp2).mp (lp.memℓp v)
    exact Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hBdd x p).1 (sq_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_right (hBdd x p).2 (sq_nonneg _))
      (hv.mul_left (Real.sqrt 3))
  have hw_tot (v : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) :
      Summable fun x : FreeGroup (Fin 2) ↦ (∑ p : Fin 2 × Bool, treeWeight x p) * ‖v x‖ ^ 2 := by
    simpa only [Finset.sum_mul] using summable_sum fun p (_ : p ∈ Finset.univ) ↦ hw_sum v p
  have hgen_bound (p : Fin 2 × Bool) :
      ‖⟪η, ρ (signedGen p) ξ⟫_ℂ‖ ≤ (∑' x : FreeGroup (Fin 2), treeWeight x p * ‖η x‖ ^ 2) +
        ∑' y : FreeGroup (Fin 2), treeWeight y (p.1, !p.2) * ‖ξ y‖ ^ 2 := by
    have hρ_app (x : FreeGroup (Fin 2)) : (ρ (signedGen p) ξ) x = ξ ((signedGen p)⁻¹ * x) := by
      rw [hρ_def, ContRepresentation.discreteLeftRegular_apply]
    have hmul_raw : Summable fun x : FreeGroup (Fin 2) ↦ ‖η x‖ * ‖(ρ (signedGen p) ξ) x‖ :=
      lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) η (ρ (signedGen p) ξ)
    have hmul_sum : Summable fun x : FreeGroup (Fin 2) ↦ ‖η x‖ * ‖ξ ((signedGen p)⁻¹ * x)‖ :=
      hmul_raw.congr fun x ↦ by rw [hρ_app]
    have hshift_sum : Summable fun x : FreeGroup (Fin 2) ↦
        treeWeight ((signedGen p)⁻¹ * x) (p.1, !p.2) * ‖ξ ((signedGen p)⁻¹ * x)‖ ^ 2 :=
      ((Equiv.mulLeft (signedGen p)⁻¹).summable_iff (f := fun y : FreeGroup (Fin 2) ↦
        treeWeight y (p.1, !p.2) * ‖ξ y‖ ^ 2)).mpr (hw_sum ξ (p.1, !p.2))
    have hshift_tsum : (∑' x : FreeGroup (Fin 2),
        treeWeight ((signedGen p)⁻¹ * x) (p.1, !p.2) * ‖ξ ((signedGen p)⁻¹ * x)‖ ^ 2) =
        ∑' y : FreeGroup (Fin 2), treeWeight y (p.1, !p.2) * ‖ξ y‖ ^ 2 :=
      (Equiv.mulLeft (signedGen p)⁻¹).tsum_eq fun y ↦ treeWeight y (p.1, !p.2) * ‖ξ y‖ ^ 2
    calc
      ‖⟪η, ρ (signedGen p) ξ⟫_ℂ‖
          = ‖∑' x : FreeGroup (Fin 2), ⟪η x, (ρ (signedGen p) ξ) x⟫_ℂ‖ := by rw [lp.inner_eq_tsum]
      _ ≤ ∑' x : FreeGroup (Fin 2), ‖⟪η x, (ρ (signedGen p) ξ) x⟫_ℂ‖ :=
          norm_tsum_le_tsum_norm (lp.summable_inner (𝕜 := ℂ) η (ρ (signedGen p) ξ)).norm
      _ ≤ ∑' x : FreeGroup (Fin 2), ‖η x‖ * ‖(ρ (signedGen p) ξ) x‖ :=
          Summable.tsum_le_tsum (fun x ↦ norm_inner_le_norm (η x) ((ρ (signedGen p) ξ) x))
            (lp.summable_inner (𝕜 := ℂ) η (ρ (signedGen p) ξ)).norm hmul_raw
      _ = ∑' x : FreeGroup (Fin 2), ‖η x‖ * ‖ξ ((signedGen p)⁻¹ * x)‖ :=
          tsum_congr fun x ↦ by rw [hρ_app]
      _ ≤ ∑' x : FreeGroup (Fin 2), (treeWeight x p * ‖η x‖ ^ 2 +
            treeWeight ((signedGen p)⁻¹ * x) (p.1, !p.2) * ‖ξ ((signedGen p)⁻¹ * x)‖ ^ 2) :=
          Summable.tsum_le_tsum
            (fun x ↦ mul_le_treeWeight_sq x p ‖η x‖ ‖ξ ((signedGen p)⁻¹ * x)‖)
            hmul_sum ((hw_sum η p).add hshift_sum)
      _ = (∑' x : FreeGroup (Fin 2), treeWeight x p * ‖η x‖ ^ 2) +
            ∑' y : FreeGroup (Fin 2), treeWeight y (p.1, !p.2) * ‖ξ y‖ ^ 2 := by
          rw [(hw_sum η p).tsum_add hshift_sum, hshift_tsum]
  let flipEquiv : Fin 2 × Bool ≃ Fin 2 × Bool := Equiv.prodCongr (Equiv.refl (Fin 2))
    { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  have hflip_sum : (∑ p : Fin 2 × Bool,
      ∑' y : FreeGroup (Fin 2), treeWeight y (p.1, !p.2) * ‖ξ y‖ ^ 2) =
      ∑ q : Fin 2 × Bool, ∑' y : FreeGroup (Fin 2), treeWeight y q * ‖ξ y‖ ^ 2 :=
    Fintype.sum_equiv flipEquiv _ _ fun _ ↦ rfl
  calc
    ‖⟪η, ContRepresentation.asAlgebraHom ρ kestenSum ξ⟫_ℂ‖
        = ‖∑ p : Fin 2 × Bool, ⟪η, ρ (signedGen p) ξ⟫_ℂ‖ := by
          rw [asAlgebraHom_kestenSum_eq_sum, sum_apply, inner_sum]
    _ ≤ ∑ p : Fin 2 × Bool, ‖⟪η, ρ (signedGen p) ξ⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ p : Fin 2 × Bool, ((∑' x : FreeGroup (Fin 2), treeWeight x p * ‖η x‖ ^ 2) +
          ∑' y : FreeGroup (Fin 2), treeWeight y (p.1, !p.2) * ‖ξ y‖ ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hgen_bound p
    _ = (∑ p : Fin 2 × Bool, ∑' x : FreeGroup (Fin 2), treeWeight x p * ‖η x‖ ^ 2) +
          ∑ q : Fin 2 × Bool, ∑' y : FreeGroup (Fin 2), treeWeight y q * ‖ξ y‖ ^ 2 := by
        rw [Finset.sum_add_distrib, hflip_sum]
    _ = (∑' x : FreeGroup (Fin 2), (∑ p : Fin 2 × Bool, treeWeight x p) * ‖η x‖ ^ 2) +
          ∑' y : FreeGroup (Fin 2), (∑ q : Fin 2 × Bool, treeWeight y q) * ‖ξ y‖ ^ 2 := by
        rw [← Summable.tsum_finsetSum (fun p _ ↦ hw_sum η p),
          ← Summable.tsum_finsetSum (fun q _ ↦ hw_sum ξ q)]
        simp_rw [Finset.sum_mul]
    _ ≤ (∑' x : FreeGroup (Fin 2), Real.sqrt 3 * ‖η x‖ ^ 2) +
          ∑' y : FreeGroup (Fin 2), Real.sqrt 3 * ‖ξ y‖ ^ 2 :=
        add_le_add
          (Summable.tsum_le_tsum
            (fun x ↦ mul_le_mul_of_nonneg_right (sum_treeWeight_le x) (sq_nonneg _))
            (hw_tot η) (hη_sum.mul_left (Real.sqrt 3)))
          (Summable.tsum_le_tsum
            (fun y ↦ mul_le_mul_of_nonneg_right (sum_treeWeight_le y) (sq_nonneg _))
            (hw_tot ξ) (hξ_sum.mul_left (Real.sqrt 3)))
    _ = Real.sqrt 3 * ‖η‖ ^ 2 + Real.sqrt 3 * ‖ξ‖ ^ 2 := by
        rw [tsum_mul_left, tsum_mul_left, hη_tsum, hξ_tsum]

/-- **Kesten operator-norm upper bound on `FreeGroup (Fin 2)`**: the operator norm of
`a + a⁻¹ + b + b⁻¹` in the discrete left regular representation on
`lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2` is at most `2 * Real.sqrt 3`. -/
theorem norm_discreteLeftRegular_kestenSum_le :
    ‖ContRepresentation.asAlgebraHom
        (ContRepresentation.discreteLeftRegular ℂ (FreeGroup (Fin 2))) kestenSum‖ ≤
      2 * Real.sqrt 3 := by
  set Q := ContRepresentation.asAlgebraHom
    (ContRepresentation.discreteLeftRegular ℂ (FreeGroup (Fin 2))) kestenSum
  refine Q.opNorm_le_bound (by positivity) fun ξ ↦ ?_
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  rcases eq_or_ne (Q ξ) 0 with hQξ | hQξ
  · rw [hQξ, norm_zero]; positivity
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hQξ_pos : 0 < ‖Q ξ‖ := norm_pos_iff.mpr hQξ
  let η₀ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 := (‖Q ξ‖⁻¹ : ℂ) • Q ξ
  let ξ₀ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 := (‖ξ‖⁻¹ : ℂ) • ξ
  have hη₀_norm : ‖η₀‖ = 1 := norm_smul_inv_norm hQξ
  have hξ₀_norm : ‖ξ₀‖ = 1 := norm_smul_inv_norm hξ
  have hpol := norm_inner_discreteLeftRegular_kestenSum_le η₀ ξ₀
  rw [hη₀_norm, hξ₀_norm, one_pow, ← two_mul, mul_one] at hpol
  have hinner : ‖⟪η₀, Q ξ₀⟫_ℂ‖ = ‖Q ξ‖ / ‖ξ‖ := by
    have hcalc : ⟪η₀, Q ξ₀⟫_ℂ = ((‖Q ξ‖ / ‖ξ‖ : ℝ) : ℂ) := by
      simp only [η₀, ξ₀, _root_.map_smul, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      rw [starRingEnd_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      push_cast; field_simp [hξ_pos.ne', hQξ_pos.ne']; norm_cast
    rw [hcalc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rwa [hinner, div_le_iff₀ hξ_pos] at hpol

/-- Kesten's symmetric generator sum on `FreeGroup (Fin 2)` has left-regular operator norm
strictly less than `4` (witnessing the strict spectral gap of `FreeGroup (Fin 2)`). -/
theorem norm_discreteLeftRegular_kestenSum_lt_four :
    ‖ContRepresentation.asAlgebraHom
        (ContRepresentation.discreteLeftRegular ℂ (FreeGroup (Fin 2))) kestenSum‖ < 4 := by
  refine norm_discreteLeftRegular_kestenSum_le.trans_lt ?_
  have hsq : (2 * Real.sqrt 3) ^ 2 < (4 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- Sharpness of the injectivity hypothesis in
`PaperLib.ContRepresentation.norm_discreteLeftRegular_asAlgebraHom_mapDomain_of_injective`: the
trivial endomorphism `1 : FreeGroup (Fin 2) →* FreeGroup (Fin 2)` maps `kestenSum` to an operator
of norm `4`, strictly larger than `‖λ_F(kestenSum)‖ ≤ 2 * Real.sqrt 3`. -/
theorem exists_monoidHom_norm_discreteLeftRegular_mapDomain_ne :
    ∃ ι : FreeGroup (Fin 2) →* FreeGroup (Fin 2),
      ‖ContRepresentation.asAlgebraHom
          (ContRepresentation.discreteLeftRegular ℂ (FreeGroup (Fin 2)))
          (MonoidAlgebra.mapDomainAlgHom ℂ ℂ ι kestenSum)‖ ≠
        ‖ContRepresentation.asAlgebraHom
            (ContRepresentation.discreteLeftRegular ℂ (FreeGroup (Fin 2))) kestenSum‖ := by
  refine ⟨1, fun heq ↦ ?_⟩
  set ρ := ContRepresentation.discreteLeftRegular ℂ (FreeGroup (Fin 2))
  have hop : ContRepresentation.asAlgebraHom ρ (MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (1 : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) kestenSum) =
      (4 : ℂ) • (1 : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) := by
    rw [mapDomainAlgHom_kestenSum]
    simp only [MonoidHom.one_apply, inv_one, _root_.map_add, _root_.map_one]
    ext f x
    simp only [add_apply, smul_apply, one_apply_eq_self, Pi.add_apply, lp.coeFn_add, lp.coeFn_smul,
      Pi.smul_apply]
    ring
  have hnorm4 : ‖ContRepresentation.asAlgebraHom ρ (MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (1 : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) kestenSum)‖ = 4 := by
    rw [hop, norm_smul]
    have hv : ‖(lp.single 2 (1 : FreeGroup (Fin 2)) (1 : ℂ) :
        lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2)‖ = 1 := by simp
    have : Nontrivial (lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) :=
      ⟨0, lp.single 2 (1 : FreeGroup (Fin 2)) (1 : ℂ), fun h0 ↦ by simp [← h0] at hv⟩
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]; norm_num
  linarith [norm_discreteLeftRegular_kestenSum_lt_four]

end KestenBound

end PaperLib.FreeGroup
