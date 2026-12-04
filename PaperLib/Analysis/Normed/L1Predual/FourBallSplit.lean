module

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.L1Predual.CompactExtensionCore1

import PaperLib.Analysis.Normed.L1Predual.FourBall

/-!
# Universe Independence of Extension Properties and Lindenstrauss 4-to-$n$ Splitting

This module bridges Lindenstrauss's finite-dimensional extension property, the almost 4-ball
intersection property, and the general almost $(n, 2)$-ball intersection property for real normed
spaces. All results are proved strictly under standard Lean axioms.

## Main results

* `PaperLib.Analysis.L1Predual.hasFiniteDimExtensionProperty_of_univ`,
  `PaperLib.Analysis.L1Predual.hasFiniteDimExtensionProperty_iff_univ`: universe independence
  of `PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty` across arbitrary domain
  universes.
* `hasAlmostFourBallIntersectionProperty_of_hasFiniteDimExtensionProperty`:
  `HasFiniteDimExtensionProperty` implies `HasAlmostFourBallIntersectionProperty`.
* `PaperLib.Analysis.L1Predual.four_functional_dual_split`: Lindenstrauss's 4-functional
  norm-splitting lemma in `StrongDual ℝ X` under the almost 4-ball intersection property.
* `PaperLib.Analysis.L1Predual.two_by_two_norm_refinement`,
  `PaperLib.Analysis.L1Predual.fin_by_two_norm_refinement`: Riesz-type norm-additive refinement
  lemmas in `StrongDual ℝ X`.
* `PaperLib.Analysis.L1Predual.n_functional_dual_split`: inductive $n$-functional skew-symmetric
  norm-additive splitting in `StrongDual ℝ X`.
* `forall_hasAlmostBallIntersectionProperty_of_hasAlmostFourBallIntersectionProperty`:
  Lindenstrauss's 4-to-$n$ theorem: the almost 4-ball intersection property implies the almost
  $(n, 2)$-ball intersection property for every `n : ℕ`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  doi:10.1090/memo/0048.
* A. J. Lazar and J. Lindenstrauss, *Banach spaces whose duals are $L_1$ spaces and their
  representing matrices*, Acta Math. **126** (1971), 165--193, doi:10.1007/bf02392030.
* Å. Lima, *Intersection properties of balls and subspaces in Banach spaces*, Trans. Amer. Math.
  Soc. **227** (1977), 1--62, doi:10.1090/s0002-9947-1977-0430747-4.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Springer-Verlag, Berlin, 1974,
  doi:10.1007/978-3-642-65762-7.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer-Verlag, Berlin, 1977,
  doi:10.1007/978-3-642-66557-8.
* P. Harmand, D. Werner, and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*,
  Springer-Verlag, Berlin, 1993, doi:10.1007/bfb0084355.
-/

public section

namespace PaperLib.Analysis.L1Predual

open Metric Set
open PaperLib.Analysis.Normed.L1Predual

universe u v w

section UniverseTransport

private structure NormModel (n : ℕ) : Type where
  normFn : (Fin n → ℝ) → ℝ
  norm_nonneg : ∀ x, 0 ≤ normFn x
  norm_smul : ∀ (c : ℝ) x, normFn (c • x) = ‖c‖ * normFn x
  norm_triangle : ∀ x y, normFn (x + y) ≤ normFn x + normFn y
  norm_eq_zero_iff : ∀ x, normFn x = 0 ↔ x = 0

private structure TransportedModel.{a} {n : ℕ} (M : NormModel n) : Type a where
  val : ULift.{a} (Fin n → ℝ)

private instance instZeroTransportedModel {n : ℕ} (M : NormModel n) :
    Zero (TransportedModel.{v} M) :=
  ⟨⟨⟨0⟩⟩⟩

private instance instAddTransportedModel {n : ℕ} (M : NormModel n) :
    Add (TransportedModel.{v} M) :=
  ⟨fun x y ↦ ⟨⟨x.val.down + y.val.down⟩⟩⟩

private instance instNegTransportedModel {n : ℕ} (M : NormModel n) :
    Neg (TransportedModel.{v} M) :=
  ⟨fun x ↦ ⟨⟨-x.val.down⟩⟩⟩

private instance instSubTransportedModel {n : ℕ} (M : NormModel n) :
    Sub (TransportedModel.{v} M) :=
  ⟨fun x y ↦ ⟨⟨x.val.down - y.val.down⟩⟩⟩

private instance instSMulNatTransportedModel {n : ℕ} (M : NormModel n) :
    SMul ℕ (TransportedModel.{v} M) :=
  ⟨fun k x ↦ ⟨⟨k • x.val.down⟩⟩⟩

private instance instSMulIntTransportedModel {n : ℕ} (M : NormModel n) :
    SMul ℤ (TransportedModel.{v} M) :=
  ⟨fun k x ↦ ⟨⟨k • x.val.down⟩⟩⟩

private instance instSMulRealTransportedModel {n : ℕ} (M : NormModel n) :
    SMul ℝ (TransportedModel.{v} M) :=
  ⟨fun c x ↦ ⟨⟨c • x.val.down⟩⟩⟩

private lemma transportedModel_val_injective {n : ℕ} (M : NormModel n) :
    Function.Injective (fun x : TransportedModel.{v} M ↦ x.val.down) := by
  intro x y h
  rcases x with ⟨⟨x⟩⟩
  rcases y with ⟨⟨y⟩⟩
  cases h
  rfl

private instance instAddCommGroupTransportedModel {n : ℕ} (M : NormModel n) :
    AddCommGroup (TransportedModel.{v} M) :=
  Function.Injective.addCommGroup (fun x : TransportedModel.{v} M ↦ x.val.down)
    (transportedModel_val_injective M)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instModuleTransportedModel {n : ℕ} (M : NormModel n) :
    Module ℝ (TransportedModel.{v} M) :=
  Function.Injective.module ℝ
    { toFun := fun x : TransportedModel.{v} M ↦ x.val.down
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (transportedModel_val_injective M)
    (fun _ _ ↦ rfl)

private instance instNormTransportedModel {n : ℕ} (M : NormModel n) :
    Norm (TransportedModel.{v} M) :=
  ⟨fun x ↦ M.normFn x.val.down⟩

private lemma transportedNormCore {n : ℕ} (M : NormModel n) :
    NormedSpace.Core ℝ (TransportedModel.{v} M) where
  norm_nonneg x := M.norm_nonneg x.val.down
  norm_smul c x := M.norm_smul c x.val.down
  norm_triangle x y := M.norm_triangle x.val.down y.val.down
  norm_eq_zero_iff x := by
    change M.normFn x.val.down = 0 ↔ x = 0
    rw [M.norm_eq_zero_iff]
    constructor
    · intro h
      exact transportedModel_val_injective M h
    · intro h
      cases h
      rfl

private noncomputable instance instNormedAddCommGroupTransportedModel {n : ℕ} (M : NormModel n) :
    NormedAddCommGroup (TransportedModel.{v} M) :=
  NormedAddCommGroup.ofCore (transportedNormCore M)

private noncomputable instance instNormedSpaceTransportedModel {n : ℕ} (M : NormModel n) :
    NormedSpace ℝ (TransportedModel.{v} M) :=
  NormedSpace.ofCore (transportedNormCore M)

private def transportedLinearEquiv {n : ℕ} (M : NormModel n) :
    TransportedModel.{v} M ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x := x.val.down
  invFun f := ⟨⟨f⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFiniteDimensionalTransportedModel {n : ℕ} (M : NormModel n) :
    FiniteDimensional ℝ (TransportedModel.{v} M) :=
  Module.Finite.equiv (transportedLinearEquiv M).symm

private noncomputable def mkNormModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (e : E ≃ₗ[ℝ] (Fin n → ℝ)) : NormModel n where
  normFn f := ‖e.symm f‖
  norm_nonneg _ := norm_nonneg _
  norm_smul c f := by rw [map_smul, norm_smul]
  norm_triangle f g := by rw [map_add]; exact norm_add_le _ _
  norm_eq_zero_iff f := by
    rw [norm_eq_zero]
    constructor
    · intro h
      have := congrArg e h
      simpa using this
    · intro h
      subst h
      simp

private noncomputable def transportLinearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (e : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    E ≃ₗᵢ[ℝ] TransportedModel.{v} (mkNormModel e) where
  toFun x := ⟨⟨e x⟩⟩
  invFun y := e.symm y.val.down
  map_add' x y := by
    apply transportedModel_val_injective
    simp only [map_add]
    rfl
  map_smul' c x := by
    apply transportedModel_val_injective
    simp only [map_smul]
    rfl
  left_inv x := e.symm_apply_apply x
  right_inv y := by
    apply transportedModel_val_injective
    exact e.apply_symm_apply y.val.down
  norm_map' x := by
    change ‖e.symm (e x)‖ = ‖x‖
    rw [e.symm_apply_apply]

/-- Transport `PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty` from domain
universe `v` to any domain universe `w` without any universe inequality between `v` and `w`. -/
theorem hasFiniteDimExtensionProperty_of_univ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, v} X) :
    PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, w} X := by
  intro Z V _ _ _ _ _ _ ι T hZ hV ε hε
  let eZ : Z ≃ₗ[ℝ] (Fin (Module.finrank ℝ Z) → ℝ) := (Module.finBasis ℝ Z).equivFun
  let eV : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun
  let φZ : Z ≃ₗᵢ[ℝ] TransportedModel.{v} (mkNormModel eZ) := transportLinearIsometryEquiv eZ
  let φV : V ≃ₗᵢ[ℝ] TransportedModel.{v} (mkNormModel eV) := transportLinearIsometryEquiv eV
  let ι' : TransportedModel.{v} (mkNormModel eZ) →ₗᵢ[ℝ]
      TransportedModel.{v} (mkNormModel eV) :=
    (φV.toLinearIsometry.comp ι).comp φZ.symm.toLinearIsometry
  let T' : TransportedModel.{v} (mkNormModel eZ) →L[ℝ] X :=
    T.comp φZ.symm.toLinearIsometry.toContinuousLinearMap
  have hZ' : Module.finrank ℝ (TransportedModel.{v} (mkNormModel eZ)) ≤ 3 := by
    simpa only [φZ.toLinearEquiv.finrank_eq] using hZ
  have hV' : Module.finrank ℝ (TransportedModel.{v} (mkNormModel eV)) =
      Module.finrank ℝ (TransportedModel.{v} (mkNormModel eZ)) + 1 := by
    simpa only [φZ.toLinearEquiv.finrank_eq, φV.toLinearEquiv.finrank_eq] using hV
  obtain ⟨T_hat', hT_hat'_ext, hT_hat'_norm⟩ :=
    hX (TransportedModel.{v} (mkNormModel eZ)) (TransportedModel.{v} (mkNormModel eV))
      ι' T' hZ' hV' ε hε
  let T_hat : V →L[ℝ] X := T_hat'.comp φV.toLinearIsometry.toContinuousLinearMap
  have hT'_le : ‖T'‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z' ↦ ?_
    change ‖T (φZ.symm z')‖ ≤ ‖T‖ * ‖z'‖
    simpa only [φZ.symm.norm_map] using T.le_opNorm (φZ.symm z')
  have hT_hat_le : ‖T_hat‖ ≤ ‖T_hat'‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T_hat') fun v₀ ↦ ?_
    change ‖T_hat' (φV v₀)‖ ≤ ‖T_hat'‖ * ‖v₀‖
    simpa only [φV.norm_map] using T_hat'.le_opNorm (φV v₀)
  refine ⟨T_hat, ?_, ?_⟩
  · ext z
    have hz' := congrArg (fun S ↦ S (φZ z)) hT_hat'_ext
    have hι' : ι' (φZ z) = φV (ι z) := by
      change φV (ι (φZ.symm (φZ z))) = φV (ι z)
      rw [φZ.symm_apply_apply]
    change T_hat' (φV (ι z)) = T z
    rw [← hι']
    simpa only [T', ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, φZ.symm_apply_apply] using hz'
  · calc ‖T_hat‖
      _ ≤ ‖T_hat'‖ := hT_hat_le
      _ ≤ (1 + ε) * ‖T'‖ := hT_hat'_norm
      _ ≤ (1 + ε) * ‖T‖ := mul_le_mul_of_nonneg_left hT'_le (by linarith)

/-- `PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty` is independent of the
domain universe. -/
theorem hasFiniteDimExtensionProperty_iff_univ {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, v} X ↔
      PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, w} X :=
  ⟨hasFiniteDimExtensionProperty_of_univ, hasFiniteDimExtensionProperty_of_univ⟩

end UniverseTransport

section ExtensionToFourBall

private lemma exists_approx_point_of_hasFiniteDimExtensionProperty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, 0} X)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (hZ : Module.finrank ℝ Z ≤ 3) (T : Z →L[ℝ] X) (hT : ‖T‖ ≤ 1)
    (y : Fin 4 → Z) (r : Fin 4 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hpair : ∀ i j, ‖y i - y j‖ ≤ r i + r j) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : X, ∀ i : Fin 4, ‖z - T (y i)‖ ≤ r i + ε := by
  let L := lp (fun _ : closedBall (0 : StrongDual ℝ Z) 1 ↦ ℝ) ⊤
  let ι₀ : Z →ₗᵢ[ℝ] L := PaperLib.Analysis.Normed.L1Predual.evalLpInftyLi Z
  have hpair_L : ∀ i j : Fin 4, i ≠ j →
      (closedBall (ι₀ (y i)) (r i) ∩ closedBall (ι₀ (y j)) (r j)).Nonempty := by
    intro i j _
    rw [CompactExtension.pairwise_closedBall_nonempty_iff (hr i) (hr j), ← map_sub, ι₀.norm_map]
    exact hpair i j
  obtain ⟨w, hw⟩ := PaperLib.Analysis.Normed.L1Predual.lp_hasBallIntersectionProperty_top
    (closedBall (0 : StrongDual ℝ Z) 1) 4 (fun i ↦ ι₀ (y i)) r hr hpair_L
  have hw' : ∀ i : Fin 4, ‖w - ι₀ (y i)‖ ≤ r i := by
    intro i
    simpa [mem_closedBall, dist_eq_norm] using mem_iInter.mp hw i
  by_cases hw_mem : w ∈ LinearMap.range ι₀.toLinearMap
  · obtain ⟨z₀, hz₀⟩ := hw_mem
    refine ⟨T z₀, fun i ↦ ?_⟩
    calc ‖T z₀ - T (y i)‖
      _ = ‖T (z₀ - y i)‖ := by rw [map_sub]
      _ ≤ ‖T‖ * ‖z₀ - y i‖ := T.le_opNorm _
      _ ≤ 1 * ‖z₀ - y i‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = ‖ι₀ (z₀ - y i)‖ := by rw [one_mul, ι₀.norm_map]
      _ = ‖w - ι₀ (y i)‖ := by
        rw [map_sub]
        change ‖ι₀.toLinearMap z₀ - ι₀ (y i)‖ = ‖w - ι₀ (y i)‖
        rw [hz₀]
      _ ≤ r i := hw' i
      _ ≤ r i + ε := le_add_of_nonneg_right hε.le
  · let R : Submodule ℝ L := LinearMap.range ι₀.toLinearMap
    let V : Submodule ℝ L := R ⊔ Submodule.span ℝ {w}
    have _ : FiniteDimensional ℝ R := Module.Finite.range ι₀.toLinearMap
    have _ : FiniteDimensional ℝ (Submodule.span ℝ ({w} : Set L)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton w)
    have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_sup _ _
    have hw_ne : w ≠ 0 := fun h0 ↦ hw_mem (h0 ▸ R.zero_mem)
    have hdisj : R ⊓ Submodule.span ℝ {w} = ⊥ :=
      disjoint_iff.mp (Submodule.disjoint_span_singleton.mpr fun h ↦ False.elim (hw_mem h))
    let eR : Z ≃ₗ[ℝ] R := LinearEquiv.ofInjective ι₀.toLinearMap ι₀.injective
    have hV_dim : Module.finrank ℝ V = Module.finrank ℝ Z + 1 := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span ℝ {w})
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hw_ne, ← eR.finrank_eq] at hdim
      exact hdim
    let ι : Z →ₗᵢ[ℝ] V :=
      { toLinearMap := ι₀.toLinearMap.codRestrict V (fun z ↦ Submodule.mem_sup_left ⟨z, rfl⟩)
        norm_map' := fun z ↦ ι₀.norm_map z }
    let S : ℝ := ∑ i : Fin 4, r i
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hr i
    let δ : ℝ := ε / (1 + S)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨T_hat, hT_hat_ext, hT_hat_norm⟩ := hX Z V ι T hZ hV_dim δ hδ
    let wV : V := ⟨w, Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)⟩
    refine ⟨T_hat wV, fun i ↦ ?_⟩
    have hT_hat_yi : T_hat (ι (y i)) = T (y i) := by
      have h := congrArg (fun S' : Z →L[ℝ] X ↦ S' (y i)) hT_hat_ext
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] using h
    have hri_le : r i ≤ S := Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)
    have hδr : δ * r i ≤ ε := by
      calc δ * r i
        _ ≤ δ * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = ε := div_mul_cancel₀ ε (by linarith)
    calc ‖T_hat wV - T (y i)‖
      _ = ‖T_hat (wV - ι (y i))‖ := by rw [← hT_hat_yi, map_sub]
      _ ≤ ‖T_hat‖ * ‖wV - ι (y i)‖ := T_hat.le_opNorm _
      _ ≤ ((1 + δ) * ‖T‖) * ‖w - ι₀ (y i)‖ :=
        mul_le_mul hT_hat_norm (le_of_eq rfl) (norm_nonneg _) (by positivity)
      _ ≤ ((1 + δ) * 1) * r i := by
        gcongr
        exact hw' i
      _ = r i + δ * r i := by ring
      _ ≤ r i + ε := add_le_add le_rfl hδr

/-- Lindenstrauss's finite-dimensional extension property (from spaces of dimension at most `3` to
codimension-`1` superspaces) implies the almost 4-ball intersection property. -/
theorem hasAlmostFourBallIntersectionProperty_of_hasFiniteDimExtensionProperty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, v} X) :
    CompactExtension.HasAlmostFourBallIntersectionProperty X := by
  classical
  change CompactExtension.HasAlmostBallIntersectionProperty X 4
  rw [CompactExtension.hasAlmostBallIntersectionProperty_iff_norm]
  intro x r hr hpair ε hε
  let y : Fin 4 → X := fun i ↦ x i - x 0
  let s : Finset X := {y 1, y 2, y 3}
  let E : Submodule ℝ X := Submodule.span ℝ (s : Set X)
  have hy_mem : ∀ i : Fin 4, y i ∈ E := by
    intro i
    fin_cases i
    · simp [y]
    · exact Submodule.subset_span (by simp [s])
    · exact Submodule.subset_span (by simp [s])
    · exact Submodule.subset_span (by simp [s])
  have _ : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  have hE_dim : Module.finrank ℝ E ≤ 3 := by
    calc Module.finrank ℝ E
      _ ≤ (s : Set X).toFinset.card := finrank_span_le_card (s : Set X)
      _ = s.card := by simp
      _ ≤ 3 := by
        calc ({y 1, y 2, y 3} : Finset X).card
          _ ≤ ({y 2, y 3} : Finset X).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({y 3} : Finset X).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
  let eE : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  let Z : Type := TransportedModel.{0} (mkNormModel eE)
  let φE : E ≃ₗᵢ[ℝ] Z := transportLinearIsometryEquiv eE
  have hZ_dim : Module.finrank ℝ Z ≤ 3 := by
    simpa only [φE.toLinearEquiv.finrank_eq] using hE_dim
  let yZ : Fin 4 → Z := fun i ↦ φE ⟨y i, hy_mem i⟩
  let T : Z →L[ℝ] X := E.subtypeL.comp φE.symm.toLinearIsometry.toContinuousLinearMap
  have hTy : ∀ i, T (yZ i) = y i := by
    intro i
    change (φE.symm (φE ⟨y i, hy_mem i⟩) : X) = y i
    rw [φE.symm_apply_apply]
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖(φE.symm z : E)‖ ≤ 1 * ‖z‖
    rw [φE.symm.norm_map, one_mul]
  have hpair_Z : ∀ i j : Fin 4, ‖yZ i - yZ j‖ ≤ r i + r j := by
    intro i j
    rw [← map_sub, φE.norm_map]
    change ‖y i - y j‖ ≤ r i + r j
    simpa only [y, sub_sub_sub_cancel_right] using hpair i j
  obtain ⟨w₀, hw₀⟩ := exists_approx_point_of_hasFiniteDimExtensionProperty
    (hasFiniteDimExtensionProperty_of_univ.{u, v, 0} hX) hZ_dim T hT_norm yZ r hr hpair_Z hε
  refine ⟨x 0 + w₀, fun i ↦ ?_⟩
  calc ‖x 0 + w₀ - x i‖
    _ = ‖w₀ - y i‖ := by simp only [y]; congr 1; abel
    _ = ‖w₀ - T (yZ i)‖ := by rw [hTy i]
    _ ≤ r i + ε := hw₀ i

end ExtensionToFourBall

section DualSplitting

private abbrev Pair4 : Type := { p : Fin 4 × Fin 4 // p.1 < p.2 }

private lemma sum_pair4_eq {M : Type*} [AddCommMonoid M] (h : Pair4 → M) :
    ∑ p : Pair4, h p =
      ∑ i : Fin 4, ∑ j : Fin 4, if hij : i < j then h ⟨(i, j), hij⟩ else 0 := by
  have h1 : (∑ p : Pair4, h p) =
      ∑ p ∈ (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
        if hp : p.1 < p.2 then h ⟨p, hp⟩ else 0 := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun p _ ↦ by simp [p.2]) ?_ ?_ ?_
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
    · intro p _
      simp [p.2]
  rw [h1, Finset.sum_filter]
  have h2 : (∑ p : Fin 4 × Fin 4,
      if p.1 < p.2 then (if hp : p.1 < p.2 then h ⟨p, hp⟩ else 0) else 0) =
      ∑ p : Fin 4 × Fin 4, if hp : p.1 < p.2 then h ⟨p, hp⟩ else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp <;> rfl
  rw [h2, Fintype.sum_prod_type]

/-- Lindenstrauss's 4-functional dual splitting lemma: if `X` satisfies the almost 4-ball
intersection property and `f₀ + f₁ + f₂ + f₃ = 0` in `StrongDual ℝ X`, then there exists a
skew-symmetric `4 × 4` matrix `(g i j)` in `StrongDual ℝ X` with `f i = ∑ j, g i j` and
`‖f i‖ = ∑ j, ‖g i j‖` for every `i : Fin 4`. -/
theorem four_functional_dual_split {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : CompactExtension.HasAlmostFourBallIntersectionProperty X)
    (f : Fin 4 → StrongDual ℝ X) (hsum : ∑ i, f i = 0) :
    ∃ g : Fin 4 → Fin 4 → StrongDual ℝ X,
      (∀ i, g i i = 0) ∧
      (∀ i j, g j i = -g i j) ∧
      (∀ i, f i = ∑ j, g i j) ∧
      (∀ i, ‖f i‖ = ∑ j, ‖g i j‖) := by
  classical
  let D : (Fin 4 → X) →ₗ[ℝ] (Pair4 → X) :=
    { toFun := fun x p ↦ x p.1.1 - x p.1.2
      map_add' := fun x₁ x₂ ↦ by ext p; simp only [Pi.add_apply]; abel
      map_smul' := fun c x ↦ by ext p; simp only [RingHom.id_apply, Pi.smul_apply, smul_sub] }
  let M : Submodule ℝ (Pair4 → X) := LinearMap.range D
  let xOf : M → Fin 4 → X := fun y ↦ Classical.choose y.2
  have hxOf : ∀ y : M, D (xOf y) = y := fun y ↦ Classical.choose_spec y.2
  have hL_invar : ∀ (x₁ x₂ : Fin 4 → X), D x₁ = D x₂ →
      ∑ i : Fin 4, f i (x₁ i) = ∑ i : Fin 4, f i (x₂ i) := by
    intro x₁ x₂ hD
    have hdiff : ∀ i : Fin 4, x₁ i - x₂ i = x₁ 0 - x₂ 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi; rfl
      · have hi0 : (0 : Fin 4) < i := Fin.pos_iff_ne_zero.mpr hi
        have hp : x₁ 0 - x₁ i = x₂ 0 - x₂ i :=
          congrArg (fun w : Pair4 → X ↦ w ⟨(0, i), hi0⟩) hD
        calc x₁ i - x₂ i
          _ = (x₁ 0 - x₂ 0) - ((x₁ 0 - x₁ i) - (x₂ 0 - x₂ i)) := by abel
          _ = x₁ 0 - x₂ 0 := by rw [hp, sub_self, sub_zero]
    have hrew : ∀ i : Fin 4, x₁ i = x₂ i + (x₁ 0 - x₂ 0) := fun i ↦ by
      rw [← hdiff i]; abel
    calc ∑ i, f i (x₁ i)
      _ = ∑ i, f i (x₂ i + (x₁ 0 - x₂ 0)) := Finset.sum_congr rfl fun i _ ↦ by rw [hrew i]
      _ = ∑ i, (f i (x₂ i) + f i (x₁ 0 - x₂ 0)) := Finset.sum_congr rfl fun i _ ↦ map_add _ _ _
      _ = (∑ i, f i (x₂ i)) + (∑ i, f i) (x₁ 0 - x₂ 0) := by
        rw [Finset.sum_add_distrib, sum_apply]
      _ = ∑ i, f i (x₂ i) := by rw [hsum, zero_apply, add_zero]
  let L₀ : M →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ i : Fin 4, f i (xOf y i)
      map_add' := fun y₁ y₂ ↦ by
        have hD : D (xOf y₁ + xOf y₂) = (y₁ + y₂ : Pair4 → X) := by
          rw [map_add, hxOf y₁, hxOf y₂]
        have hinv := hL_invar (xOf (y₁ + y₂)) (xOf y₁ + xOf y₂) ((hxOf (y₁ + y₂)).trans hD.symm)
        rw [hinv]
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        have hD : D (c • xOf y) = ((c • y : M) : Pair4 → X) := by
          rw [map_smul, hxOf y]; rfl
        have hinv := hL_invar (xOf (c • y)) (c • xOf y) ((hxOf (c • y)).trans hD.symm)
        rw [hinv]
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum] }
  let C : ℝ := (1 / 2 : ℝ) * ∑ i : Fin 4, ‖f i‖
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hL_bound : ∀ y : M, ‖L₀ y‖ ≤ C * ‖y‖ := by
    intro y
    let x := xOf y
    let r : Fin 4 → ℝ := fun _ ↦ ‖(y : Pair4 → X)‖ / 2
    have hr : ∀ i, 0 ≤ r i := fun _ ↦ div_nonneg (norm_nonneg _) zero_le_two
    have hpair : ∀ i j : Fin 4, ‖x i - x j‖ ≤ r i + r j := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hxy : x i - x j = (y : Pair4 → X) ⟨(i, j), hij⟩ :=
          congrArg (fun w : Pair4 → X ↦ w ⟨(i, j), hij⟩) (hxOf y)
        rw [hxy]
        have hle := norm_le_pi_norm (y : Pair4 → X) ⟨(i, j), hij⟩
        dsimp [r]
        linarith
      · simp only [sub_self, norm_zero]
        dsimp [r]
        positivity
      · have hxy : x j - x i = (y : Pair4 → X) ⟨(j, i), hji⟩ :=
          congrArg (fun w : Pair4 → X ↦ w ⟨(j, i), hji⟩) (hxOf y)
        rw [norm_sub_rev, hxy]
        have hle := norm_le_pi_norm (y : Pair4 → X) ⟨(j, i), hji⟩
        dsimp [r]
        linarith
    have h1 := CompactExtension.dual_ineq_of_hasAlmostBallIntersectionProperty
      hX x r hr hpair f hsum
    have hsum_neg : ∑ i : Fin 4, (-f i) = 0 := by simp [Finset.sum_neg_distrib, hsum]
    have h2 := CompactExtension.dual_ineq_of_hasAlmostBallIntersectionProperty
      hX x r hr hpair (fun i ↦ -f i) hsum_neg
    have hsum_r : ∑ i : Fin 4, r i * ‖f i‖ = C * ‖y‖ := by
      dsimp [r, C]
      rw [← Finset.mul_sum]
      change (‖(y : Pair4 → X)‖ / 2) * ∑ i, ‖f i‖ = (1 / 2 * ∑ i, ‖f i‖) * ‖(y : Pair4 → X)‖
      ring
    have hsum_r_neg : ∑ i : Fin 4, r i * ‖-f i‖ = C * ‖y‖ := by
      simp only [norm_neg, hsum_r]
    have h1' : L₀ y ≤ C * ‖y‖ := by
      change ∑ i, f i (x i) ≤ C * ‖y‖
      linarith [h1, hsum_r]
    have h2' : -(L₀ y) ≤ C * ‖y‖ := by
      change -(∑ i, f i (x i)) ≤ C * ‖y‖
      have hneg_eq : ∑ i, (-f i) (x i) = -(∑ i, f i (x i)) := by
        simp [Finset.sum_neg_distrib]
      linarith [h2, hsum_r_neg, hneg_eq]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1'⟩
  let L : StrongDual ℝ M := L₀.mkContinuous C hL_bound
  have hL_norm : ‖L‖ ≤ C := L₀.mkContinuous_norm_le hC hL_bound
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq M L
  let φ : Pair4 → StrongDual ℝ X :=
    fun p ↦ Φ.comp (ContinuousLinearMap.single ℝ (fun _ : Pair4 ↦ X) p)
  have hΦ_sum : ∀ w : Pair4 → X, Φ w = ∑ p : Pair4, φ p (w p) := by
    intro w
    have hw : w = ∑ p : Pair4, Pi.single p (w p) := (Finset.univ_sum_single w).symm
    conv_lhs => rw [hw, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ rfl
  have hsum_φ_le : ∑ p : Pair4, ‖φ p‖ ≤ ‖Φ‖ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have : Nonempty Pair4 := ⟨⟨(0, 1), by decide⟩⟩
    have hcard : 0 < (Fintype.card Pair4 : ℝ) := by positivity
    have hv_ex : ∀ p : Pair4, ∃ v : X, ‖v‖ ≤ 1 ∧ ‖φ p‖ - δ / Fintype.card Pair4 ≤ φ p v := by
      intro p
      by_cases hp0 : ‖φ p‖ = 0
      · refine ⟨0, by simp, ?_⟩
        rw [hp0, map_zero, zero_sub]
        have : 0 ≤ δ / Fintype.card Pair4 := by positivity
        linarith
      · have hp_pos : 0 < ‖φ p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
        set c : ℝ := ‖φ p‖ - δ / Fintype.card Pair4
        have hdiv : 0 < δ / Fintype.card Pair4 := by positivity
        have hlt : c < ‖φ p‖ := by dsimp [c]; linarith
        by_cases hc0 : c ≤ 0
        · refine ⟨0, by simp, by simpa using hc0⟩
        · push Not at hc0
          have hex : ∃ u : X, c * ‖u‖ < ‖φ p u‖ := by
            by_contra hall
            push Not at hall
            exact absurd (ContinuousLinearMap.opNorm_le_bound (φ p) hc0.le hall) (not_le.mpr hlt)
          obtain ⟨u, hu⟩ := hex
          have hu_pos : 0 < ‖u‖ := by
            by_contra hle
            have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
            simp [hu0] at hu
          let sgn : ℝ := if 0 ≤ φ p u then 1 else -1
          refine ⟨(sgn * ‖u‖⁻¹) • u, ?_, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hu_pos.le)]
            have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
            rw [hsgn, one_mul, inv_mul_cancel₀ hu_pos.ne']
          · have hval : φ p ((sgn * ‖u‖⁻¹) • u) = ‖φ p u‖ / ‖u‖ := by
              rw [map_smul, smul_eq_mul, Real.norm_eq_abs]
              dsimp [sgn]
              split_ifs with h0
              · rw [abs_of_nonneg h0, one_mul, div_eq_inv_mul, mul_comm]
              · rw [abs_of_neg (not_le.mp h0), neg_one_mul, div_eq_inv_mul]
                ring
            rw [hval, le_div_iff₀ hu_pos]
            exact hu.le
    choose v hv_norm hv_val using hv_ex
    have hv_pi_norm : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hv_norm
    have hΦv : Φ v ≤ ‖Φ‖ := by
      calc Φ v ≤ ‖Φ v‖ := Real.le_norm_self _
        _ ≤ ‖Φ‖ * ‖v‖ := Φ.le_opNorm v
        _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left hv_pi_norm (norm_nonneg _)
        _ = ‖Φ‖ := mul_one _
    have hsum_lb : ∑ p : Pair4, ‖φ p‖ - δ ≤ ∑ p : Pair4, φ p (v p) := by
      calc ∑ p : Pair4, ‖φ p‖ - δ
        _ = ∑ p : Pair4, (‖φ p‖ - δ / Fintype.card Pair4) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel₀ _ hcard.ne']
        _ ≤ ∑ p : Pair4, φ p (v p) := Finset.sum_le_sum fun p _ ↦ hv_val p
    rw [← hΦ_sum v] at hsum_lb
    linarith
  let g : Fin 4 → Fin 4 → StrongDual ℝ X := fun i j ↦
    if hij : i < j then φ ⟨(i, j), hij⟩
    else if hji : j < i then -φ ⟨(j, i), hji⟩
    else 0
  have hg_diag : ∀ i, g i i = 0 := fun i ↦ by simp [g]
  have hg_skew : ∀ i j, g j i = -g i j := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ (j < i) := lt_asymm hij
      simp [g, hij, hnot]
    · simp [g]
    · have hnot : ¬ (i < j) := lt_asymm hji
      simp [g, hji, hnot]
  have hg_sum : ∀ i₀ : Fin 4, f i₀ = ∑ j : Fin 4, g i₀ j := by
    intro i₀
    ext z
    let x : Fin 4 → X := Pi.single i₀ z
    let y : M := ⟨D x, ⟨x, rfl⟩⟩
    have hL_eval : Φ (y : Pair4 → X) = f i₀ z := by
      rw [hΦ_ext y]
      change L₀ y = f i₀ z
      have hinv := hL_invar (xOf y) x (hxOf y)
      change ∑ i, f i (xOf y i) = f i₀ z
      rw [hinv]
      simp only [x, Pi.single_apply]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    have hΦ_eval : Φ (y : Pair4 → X) = ∑ j : Fin 4, g i₀ j z := by
      rw [hΦ_sum (y : Pair4 → X)]
      change ∑ p : Pair4, φ p (x p.1.1 - x p.1.2) = ∑ j : Fin 4, g i₀ j z
      rw [sum_pair4_eq]
      fin_cases i₀ <;>
      · simp only [Fin.sum_univ_four, Fin.isValue, x, Pi.single_apply, g, add_assoc]
        norm_num
    have hz_eq := hL_eval.symm.trans hΦ_eval
    simpa only [sum_apply] using hz_eq
  have hnorm_sum_g : ∑ i : Fin 4, ∑ j : Fin 4, ‖g i j‖ = 2 * ∑ p : Pair4, ‖φ p‖ := by
    rw [sum_pair4_eq, two_mul]
    have hswap : (∑ i : Fin 4, ∑ j : Fin 4, if hij : i < j then ‖φ ⟨(i, j), hij⟩‖ else 0) =
        ∑ i : Fin 4, ∑ j : Fin 4, if hji : j < i then ‖φ ⟨(j, i), hji⟩‖ else 0 := by
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i; arg 2; ext j
      rw [show ‖g i j‖ =
          (if hij : i < j then ‖φ ⟨(i, j), hij⟩‖ else 0) +
            (if hji : j < i then ‖φ ⟨(j, i), hji⟩‖ else 0) by
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [g, hij, lt_asymm hij]
        · simp [g]
        · simp [g, hji, lt_asymm hji, norm_neg]]
    simp only [Finset.sum_add_distrib]
    rw [← hswap]
  have hle_each : ∀ i : Fin 4, ‖f i‖ ≤ ∑ j : Fin 4, ‖g i j‖ := fun i ↦ by
    rw [hg_sum i]
    exact norm_sum_le _ _
  have hsum_eq : ∑ i : Fin 4, ‖f i‖ = ∑ i : Fin 4, ∑ j : Fin 4, ‖g i j‖ := by
    refine le_antisymm (Finset.sum_le_sum fun i _ ↦ hle_each i) ?_
    rw [hnorm_sum_g]
    calc 2 * ∑ p : Pair4, ‖φ p‖
      _ ≤ 2 * ‖Φ‖ := mul_le_mul_of_nonneg_left hsum_φ_le zero_le_two
      _ = 2 * ‖L‖ := by rw [hΦ_norm]
      _ ≤ 2 * C := mul_le_mul_of_nonneg_left hL_norm zero_le_two
      _ = ∑ i : Fin 4, ‖f i‖ := by dsimp [C]; ring
  have hnorm_each : ∀ i : Fin 4, ‖f i‖ = ∑ j : Fin 4, ‖g i j‖ := by
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle_each j)).mp hsum_eq i (Finset.mem_univ i)
  exact ⟨g, hg_diag, hg_skew, hg_sum, hnorm_each⟩

private lemma four_split_zero_of_norm_add_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : Fin 4 → StrongDual ℝ X) (g : Fin 4 → Fin 4 → StrongDual ℝ X)
    (hdiag : ∀ i, g i i = 0) (hskew : ∀ i j, g j i = -g i j)
    (hsum : ∀ i, f i = ∑ j, g i j) (hnorm : ∀ i, ‖f i‖ = ∑ j, ‖g i j‖)
    (h01 : ‖f 0 + f 1‖ = ‖f 0‖ + ‖f 1‖) : g 0 1 = 0 := by
  have heq : f 0 + f 1 = g 0 2 + g 0 3 + g 1 2 + g 1 3 := by
    rw [hsum 0, hsum 1, Fin.sum_univ_four, Fin.sum_univ_four, hdiag 0, hdiag 1, hskew 0 1]
    abel
  have htri : ‖f 0 + f 1‖ ≤ ‖g 0 2‖ + ‖g 0 3‖ + ‖g 1 2‖ + ‖g 1 3‖ := by
    rw [heq]
    calc ‖g 0 2 + g 0 3 + g 1 2 + g 1 3‖
      _ ≤ ‖g 0 2 + g 0 3 + g 1 2‖ + ‖g 1 3‖ := norm_add_le _ _
      _ ≤ ‖g 0 2 + g 0 3‖ + ‖g 1 2‖ + ‖g 1 3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖g 0 2‖ + ‖g 0 3‖ + ‖g 1 2‖ + ‖g 1 3‖ := by gcongr; exact norm_add_le _ _
  have hsum01 : ‖f 0‖ + ‖f 1‖ =
      2 * ‖g 0 1‖ + (‖g 0 2‖ + ‖g 0 3‖ + ‖g 1 2‖ + ‖g 1 3‖) := by
    rw [hnorm 0, hnorm 1, Fin.sum_univ_four, Fin.sum_univ_four, hdiag 0, hdiag 1,
      hskew 0 1, norm_neg, norm_zero]
    ring
  have hle0 : ‖g 0 1‖ ≤ 0 := by linarith
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- Two-by-two norm-additive refinement in `StrongDual ℝ X`: if `a₀ + a₁ = b₀ + b₁` with
`‖a₀ + a₁‖ = ‖a₀‖ + ‖a₁‖` and `‖b₀ + b₁‖ = ‖b₀‖ + ‖b₁‖`, then there exist `c i j` splitting
every `a i` and `b j` norm-additively. -/
theorem two_by_two_norm_refinement {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : CompactExtension.HasAlmostFourBallIntersectionProperty X)
    (a b : Fin 2 → StrongDual ℝ X)
    (heq : ∑ i, a i = ∑ j, b j)
    (ha : ‖∑ i, a i‖ = ∑ i, ‖a i‖)
    (hb : ‖∑ j, b j‖ = ∑ j, ‖b j‖) :
    ∃ c : Fin 2 → Fin 2 → StrongDual ℝ X,
      (∀ i, a i = ∑ j, c i j) ∧
      (∀ j, b j = ∑ i, c i j) ∧
      (∀ i, ‖a i‖ = ∑ j, ‖c i j‖) ∧
      (∀ j, ‖b j‖ = ∑ i, ‖c i j‖) := by
  let f : Fin 4 → StrongDual ℝ X := ![a 0, a 1, -b 0, -b 1]
  have hsum_f : ∑ i : Fin 4, f i = 0 := by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at heq
    dsimp [f]
    calc a 0 + a 1 + -b 0 + -b 1 = (a 0 + a 1) - (b 0 + b 1) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  obtain ⟨g, hg_diag, hg_skew, hg_sum, hg_norm⟩ := four_functional_dual_split hX f hsum_f
  have ha' : ‖f 0 + f 1‖ = ‖f 0‖ + ‖f 1‖ := by
    simpa only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two] using ha
  have hg01 : g 0 1 = 0 :=
    four_split_zero_of_norm_add_eq f g hg_diag hg_skew hg_sum hg_norm ha'
  have hg10 : g 1 0 = 0 := by rw [hg_skew, hg01, neg_zero]
  have hg23 : g 2 3 = 0 := by
    have heq23 : f 2 + f 3 = -(g 0 2 + g 1 2 + g 0 3 + g 1 3) := by
      rw [hg_sum 2, hg_sum 3, Fin.sum_univ_four, Fin.sum_univ_four, hg_diag 2, hg_diag 3,
        hg_skew 0 2, hg_skew 1 2, hg_skew 0 3, hg_skew 1 3, hg_skew 2 3]
      abel
    have htri23 : ‖f 2 + f 3‖ ≤ ‖g 0 2‖ + ‖g 1 2‖ + ‖g 0 3‖ + ‖g 1 3‖ := by
      rw [heq23, norm_neg]
      calc ‖g 0 2 + g 1 2 + g 0 3 + g 1 3‖
        _ ≤ ‖g 0 2 + g 1 2 + g 0 3‖ + ‖g 1 3‖ := norm_add_le _ _
        _ ≤ ‖g 0 2 + g 1 2‖ + ‖g 0 3‖ + ‖g 1 3‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖g 0 2‖ + ‖g 1 2‖ + ‖g 0 3‖ + ‖g 1 3‖ := by gcongr; exact norm_add_le _ _
    have hsum23 : ‖f 2‖ + ‖f 3‖ =
        2 * ‖g 2 3‖ + (‖g 0 2‖ + ‖g 1 2‖ + ‖g 0 3‖ + ‖g 1 3‖) := by
      rw [hg_norm 2, hg_norm 3, Fin.sum_univ_four, Fin.sum_univ_four, hg_diag 2, hg_diag 3,
        hg_skew 0 2, hg_skew 1 2, hg_skew 0 3, hg_skew 1 3, hg_skew 2 3,
        norm_neg, norm_neg, norm_neg, norm_neg, norm_neg, norm_zero]
      ring
    have hb23 : ‖f 2 + f 3‖ = ‖f 2‖ + ‖f 3‖ := by
      have hf2 : f 2 = -b 0 := rfl
      have hf3 : f 3 = -b 1 := rfl
      rw [hf2, hf3, norm_neg, norm_neg, show -b 0 + -b 1 = -(b 0 + b 1) by abel, norm_neg]
      simpa only [Fin.sum_univ_two] using hb
    have hle0 : ‖g 2 3‖ ≤ 0 := by linarith
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  have hg32 : g 3 2 = 0 := by rw [hg_skew, hg23, neg_zero]
  refine ⟨fun i j ↦ if i = 0 then (if j = 0 then g 0 2 else g 0 3)
      else (if j = 0 then g 1 2 else g 1 3), ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · have h0 := hg_sum 0
      rw [Fin.sum_univ_four, hg_diag 0, hg01] at h0
      simpa [f, Fin.sum_univ_two] using h0
    · have h1 := hg_sum 1
      rw [Fin.sum_univ_four, hg_diag 1, hg10] at h1
      simpa [f, Fin.sum_univ_two] using h1
  · intro j
    fin_cases j
    · have h2 := hg_sum 2
      rw [Fin.sum_univ_four, hg_diag 2, hg23, hg_skew 0 2, hg_skew 1 2] at h2
      have hb0 : f 2 = -b 0 := rfl
      rw [hb0] at h2
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      calc b 0 = -(-b 0) := (neg_neg _).symm
        _ = -(-g 0 2 + -g 1 2 + 0 + 0) := by rw [h2]
        _ = g 0 2 + g 1 2 := by abel
    · have h3 := hg_sum 3
      rw [Fin.sum_univ_four, hg_diag 3, hg32, hg_skew 0 3, hg_skew 1 3] at h3
      have hb1 : f 3 = -b 1 := rfl
      rw [hb1] at h3
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      calc b 1 = -(-b 1) := (neg_neg _).symm
        _ = -(-g 0 3 + -g 1 3 + 0 + 0) := by rw [h3]
        _ = g 0 3 + g 1 3 := by abel
  · intro i
    fin_cases i
    · have h0 := hg_norm 0
      rw [Fin.sum_univ_four, hg_diag 0, hg01, norm_zero] at h0
      simpa [f, Fin.sum_univ_two] using h0
    · have h1 := hg_norm 1
      rw [Fin.sum_univ_four, hg_diag 1, hg10, norm_zero] at h1
      simpa [f, Fin.sum_univ_two] using h1
  · intro j
    fin_cases j
    · have h2 := hg_norm 2
      rw [Fin.sum_univ_four, hg_diag 2, hg23, hg_skew 0 2, hg_skew 1 2, norm_neg, norm_neg,
        norm_zero] at h2
      have hb0 : ‖f 2‖ = ‖b 0‖ := norm_neg _
      rw [hb0] at h2
      simpa [Fin.sum_univ_two] using h2
    · have h3 := hg_norm 3
      rw [Fin.sum_univ_four, hg_diag 3, hg32, hg_skew 0 3, hg_skew 1 3, norm_neg, norm_neg,
        norm_zero] at h3
      have hb1 : ‖f 3‖ = ‖b 1‖ := norm_neg _
      rw [hb1] at h3
      simpa [Fin.sum_univ_two] using h3

/-- Finite-by-two norm-additive refinement in `StrongDual ℝ X`: if `∑ i : Fin m, a i = b 0 + b 1`
norm-additively on both sides, then there exist `c : Fin m → Fin 2 → StrongDual ℝ X` refining
both decompositions norm-additively. -/
theorem fin_by_two_norm_refinement {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : CompactExtension.HasAlmostFourBallIntersectionProperty X) :
    ∀ {m : ℕ} (a : Fin m → StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X),
      ∑ i, a i = ∑ j, b j →
      ‖∑ i, a i‖ = ∑ i, ‖a i‖ →
      ‖∑ j, b j‖ = ∑ j, ‖b j‖ →
      ∃ c : Fin m → Fin 2 → StrongDual ℝ X,
        (∀ i, a i = ∑ j, c i j) ∧
        (∀ j, b j = ∑ i, c i j) ∧
        (∀ i, ‖a i‖ = ∑ j, ‖c i j‖) ∧
        (∀ j, ‖b j‖ = ∑ i, ‖c i j‖)
  | 0, _, b, heq, _, hb => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
    have hsum0 : ∑ j : Fin 2, ‖b j‖ = 0 := by rw [← hb, ← heq, norm_zero]
    have hb0 : ∀ j : Fin 2, b j = 0 := fun j ↦ norm_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg _).mp hsum0 j (Finset.mem_univ j)
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ by simp [hb0 j],
      fun i ↦ Fin.elim0 i, fun j ↦ by simp [hb0 j]⟩
  | 1, a, b, heq, _, hb => by
    have h0 : a 0 = b 0 + b 1 := by simpa [Fin.sum_univ_two] using heq
    refine ⟨fun _ j ↦ b j, fun i ↦ ?_, fun j ↦ by simp, fun i ↦ ?_, fun j ↦ by simp⟩
    · fin_cases i; dsimp; simpa [Fin.sum_univ_two] using h0
    · fin_cases i; dsimp; rw [h0]; simpa [Fin.sum_univ_two] using hb
  | k + 2, a, b, heq, ha, hb => by
    let a' : Fin (k + 1) → StrongDual ℝ X :=
      Fin.cons (a 0 + a 1) (fun i : Fin k ↦ a i.succ.succ)
    have h1 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
    have hsum_a' : ∑ i : Fin (k + 1), a' i = ∑ i : Fin (k + 2), a i := by
      rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [a', Fin.cons_zero, Fin.cons_succ, h1]
      abel
    have hnorm_le : ‖∑ i : Fin (k + 1), a' i‖ ≤ ∑ i : Fin (k + 1), ‖a' i‖ := norm_sum_le _ _
    have hnorm_mid : ∑ i : Fin (k + 1), ‖a' i‖ ≤ ∑ i : Fin (k + 2), ‖a i‖ := by
      rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [a', Fin.cons_zero, Fin.cons_succ, h1]
      have h01 := norm_add_le (a 0) (a 1)
      linarith
    have hnorm_eq_all : ‖∑ i : Fin (k + 1), a' i‖ = ∑ i : Fin (k + 1), ‖a' i‖ := by
      rw [hsum_a', ha] at hnorm_le ⊢
      exact le_antisymm hnorm_le hnorm_mid
    have ha01 : ‖a 0 + a 1‖ = ‖a 0‖ + ‖a 1‖ := by
      have hsum_mid : ∑ i : Fin (k + 1), ‖a' i‖ = ∑ i : Fin (k + 2), ‖a i‖ := by
        rw [← hnorm_eq_all, hsum_a', ha]
      rw [Fin.sum_univ_succ] at hsum_mid
      conv_lhs at hsum_mid => simp only [a', Fin.cons_zero, Fin.cons_succ]
      conv_rhs at hsum_mid => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [h1]
      linarith
    obtain ⟨d, hd_row, hd_col, hd_row_norm, hd_col_norm⟩ :=
      fin_by_two_norm_refinement hX a' b (hsum_a'.trans heq) hnorm_eq_all hb
    have hd0_eq : ∑ i : Fin 2, ![a 0, a 1] i = ∑ j : Fin 2, d 0 j := by
      rw [Fin.sum_univ_two]
      exact hd_row 0
    have hd0_norm : ‖∑ j : Fin 2, d 0 j‖ = ∑ j : Fin 2, ‖d 0 j‖ := by
      rw [← hd_row 0]
      exact hd_row_norm 0
    have ha01_sum : ‖∑ i : Fin 2, ![a 0, a 1] i‖ = ∑ i : Fin 2, ‖![a 0, a 1] i‖ := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using ha01
    obtain ⟨e, he_row, he_col, he_row_norm, he_col_norm⟩ :=
      two_by_two_norm_refinement hX ![a 0, a 1] (d 0) hd0_eq ha01_sum hd0_norm
    let c : Fin (k + 2) → Fin 2 → StrongDual ℝ X :=
      Fin.cons (e 0) (Fin.cons (e 1) (fun i : Fin k ↦ d i.succ))
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (Fin.cases ?_ (fun i' ↦ ?_)) i
      · exact he_row 0
      · exact he_row 1
      · simpa only [c, a', Fin.cons_succ] using hd_row i'.succ
    · intro j
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [c, Fin.cons_zero, Fin.cons_succ]
      have hcol := hd_col j
      rw [Fin.sum_univ_succ] at hcol
      have hej := he_col j
      rw [Fin.sum_univ_two] at hej
      rw [← add_assoc, ← hej, hcol]
    · intro i
      refine Fin.cases ?_ (Fin.cases ?_ (fun i' ↦ ?_)) i
      · exact he_row_norm 0
      · exact he_row_norm 1
      · simpa only [c, a', Fin.cons_succ] using hd_row_norm i'.succ
    · intro j
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [c, Fin.cons_zero, Fin.cons_succ]
      have hcol := hd_col_norm j
      rw [Fin.sum_univ_succ] at hcol
      have hej := he_col_norm j
      rw [Fin.sum_univ_two] at hej
      rw [← add_assoc, ← hej, hcol]

private lemma assemble_split_matrix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (f : Fin (m + 2) → StrongDual ℝ X)
    (g : Fin (m + 1) → Fin (m + 1) → StrongDual ℝ X)
    (hdiag : ∀ i, g i i = 0) (hskew : ∀ i j, g j i = -g i j)
    (hrow : ∀ i : Fin m, f i.castSucc.castSucc = ∑ j, g i.castSucc j)
    (hnorm : ∀ i : Fin m, ‖f i.castSucc.castSucc‖ = ∑ j, ‖g i.castSucc j‖)
    (u : Fin m → Fin 2 → StrongDual ℝ X) (w : StrongDual ℝ X)
    (hu_sum : ∀ i : Fin m, u i 0 + u i 1 = g (Fin.last m) i.castSucc)
    (hu_norm : ∀ i : Fin m, ‖u i 0‖ + ‖u i 1‖ = ‖g (Fin.last m) i.castSucc‖)
    (hfM_eq : f (Fin.last m).castSucc = ∑ j : Fin m, u j 0 - w)
    (hfM_norm : ‖f (Fin.last m).castSucc‖ = ∑ j : Fin m, ‖u j 0‖ + ‖w‖)
    (hfL_eq : f (Fin.last (m + 1)) = ∑ j : Fin m, u j 1 + w)
    (hfL_norm : ‖f (Fin.last (m + 1))‖ = ∑ j : Fin m, ‖u j 1‖ + ‖w‖) :
    ∃ G : Fin (m + 2) → Fin (m + 2) → StrongDual ℝ X,
      (∀ i, G i i = 0) ∧
      (∀ i j, G j i = -G i j) ∧
      (∀ i, f i = ∑ j, G i j) ∧
      (∀ i, ‖f i‖ = ∑ j, ‖G i j‖) := by
  let row (i : Fin m) : Fin (m + 2) → StrongDual ℝ X :=
    Fin.snoc (Fin.snoc (fun j : Fin m ↦ g i.castSucc j.castSucc) (-u i 0)) (-u i 1)
  let rowM : Fin (m + 2) → StrongDual ℝ X :=
    Fin.snoc (Fin.snoc (fun j : Fin m ↦ u j 0) 0) (-w)
  let rowL : Fin (m + 2) → StrongDual ℝ X :=
    Fin.snoc (Fin.snoc (fun j : Fin m ↦ u j 1) w) 0
  let G : Fin (m + 2) → Fin (m + 2) → StrongDual ℝ X :=
    Fin.snoc (Fin.snoc row rowM) rowL
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i' ↦ ?_)) i
    · simp only [G, rowL, Fin.snoc_last]
    · simp only [G, rowM, Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [G, row, Fin.snoc_castSucc, hdiag]
  · intro i j
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i' ↦ ?_)) i <;>
      refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun j' ↦ ?_)) j <;>
      simp only [G, row, rowM, rowL, Fin.snoc_last, Fin.snoc_castSucc, neg_zero, neg_neg]
    exact hskew i'.castSucc j'.castSucc
  · intro i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i' ↦ ?_)) i
    · simp only [G, Fin.snoc_last]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [rowL, Fin.snoc_last, Fin.snoc_castSucc, add_zero]
      exact hfL_eq
    · simp only [G, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [rowM, Fin.snoc_last, Fin.snoc_castSucc, add_zero]
      rw [hfM_eq]
      abel
    · simp only [G, Fin.snoc_castSucc]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [row, Fin.snoc_last, Fin.snoc_castSucc]
      have hi' := hrow i'
      rw [Fin.sum_univ_castSucc] at hi'
      have hu_neg : -u i' 0 + -u i' 1 = g i'.castSucc (Fin.last m) := by
        rw [hskew, ← hu_sum i']
        abel
      rw [add_assoc, hu_neg, ← hi']
  · intro i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i' ↦ ?_)) i
    · simp only [G, Fin.snoc_last]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [rowL, Fin.snoc_last, Fin.snoc_castSucc, norm_zero, add_zero]
      exact hfL_norm
    · simp only [G, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [rowM, Fin.snoc_last, Fin.snoc_castSucc, norm_zero, norm_neg, add_zero]
      exact hfM_norm
    · simp only [G, Fin.snoc_castSucc]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [row, Fin.snoc_last, Fin.snoc_castSucc, norm_neg]
      have hi' := hnorm i'
      rw [Fin.sum_univ_castSucc] at hi'
      have hu_neg : ‖u i' 0‖ + ‖u i' 1‖ = ‖g i'.castSucc (Fin.last m)‖ := by
        rw [hskew, norm_neg, hu_norm i']
      rw [add_assoc, hu_neg, ← hi']

/-- Lindenstrauss's inductive `n`-functional dual splitting theorem: for every `n : ℕ` and any
`f : Fin n → StrongDual ℝ X` with `∑ i, f i = 0`, if `X` has the almost 4-ball intersection
property, then `f` decomposes as row sums of a skew-symmetric `n × n` matrix `g` in
`StrongDual ℝ X` with `‖f i‖ = ∑ j, ‖g i j‖`. -/
theorem n_functional_dual_split {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : CompactExtension.HasAlmostFourBallIntersectionProperty X) :
    ∀ (n : ℕ) (f : Fin n → StrongDual ℝ X), ∑ i, f i = 0 →
      ∃ g : Fin n → Fin n → StrongDual ℝ X,
        (∀ i, g i i = 0) ∧
        (∀ i j, g j i = -g i j) ∧
        (∀ i, f i = ∑ j, g i j) ∧
        (∀ i, ‖f i‖ = ∑ j, ‖g i j‖)
  | 0, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | 1, f, hsum => by
    have hf0 : f 0 = 0 := by simpa using hsum
    exact ⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun _ _ ↦ neg_zero.symm,
      fun i ↦ by fin_cases i; simp [hf0], fun i ↦ by fin_cases i; simp [hf0]⟩
  | 2, f, hsum => by
    rw [Fin.sum_univ_two] at hsum
    have hf1 : f 1 = -f 0 := eq_neg_of_add_eq_zero_right hsum
    refine ⟨fun i j ↦ if i = j then 0 else if i = 0 then f 0 else -f 0, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i; fin_cases i <;> simp [Fin.sum_univ_two, hf1]
    · intro i; fin_cases i <;> simp [Fin.sum_univ_two, hf1]
  | 3, f, hsum => by
    let f4 : Fin 4 → StrongDual ℝ X := ![f 0, f 1, f 2, 0]
    have hsum4 : ∑ i : Fin 4, f4 i = 0 := by
      rw [Fin.sum_univ_four]
      rw [Fin.sum_univ_three] at hsum
      simpa [f4] using hsum
    obtain ⟨g4, hdiag4, hskew4, hrow4, hnorm4⟩ := four_functional_dual_split hX f4 hsum4
    have hnorm3 : ∑ j : Fin 4, ‖g4 3 j‖ = 0 := by
      have := (hnorm4 3).symm
      simpa [f4] using this
    have hg3_zero : ∀ j : Fin 4, g4 3 j = 0 := fun j ↦ norm_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg _).mp hnorm3 j (Finset.mem_univ j)
    have hgi3_zero : ∀ i : Fin 4, g4 i 3 = 0 := fun i ↦ by
      have h := hskew4 i 3
      rw [hg3_zero i] at h
      exact neg_eq_zero.mp h.symm
    refine ⟨fun i j ↦ g4 i.castSucc j.castSucc, fun i ↦ hdiag4 i.castSucc,
      fun i j ↦ hskew4 i.castSucc j.castSucc, ?_, ?_⟩
    · intro i
      have hi := hrow4 i.castSucc
      rw [Fin.sum_univ_castSucc] at hi
      have h3 : g4 i.castSucc (Fin.last 3) = 0 := hgi3_zero i.castSucc
      rw [h3, add_zero] at hi
      have hfi : f4 i.castSucc = f i := by fin_cases i <;> rfl
      rw [← hfi, hi]
    · intro i
      have hi := hnorm4 i.castSucc
      rw [Fin.sum_univ_castSucc] at hi
      have h3 : g4 i.castSucc (Fin.last 3) = 0 := hgi3_zero i.castSucc
      rw [h3, norm_zero, add_zero] at hi
      have hfi : f4 i.castSucc = f i := by fin_cases i <;> rfl
      rw [← hfi, hi]
  | 4, f, hsum => four_functional_dual_split hX f hsum
  | k + 5, f, hsum => by
    let f_pre : Fin (k + 3) → StrongDual ℝ X := fun i ↦ f i.castSucc.castSucc
    let fM : StrongDual ℝ X := f (Fin.last (k + 3)).castSucc
    let fL : StrongDual ℝ X := f (Fin.last (k + 4))
    let f' : Fin (k + 4) → StrongDual ℝ X := Fin.snoc f_pre (fM + fL)
    have hsum' : ∑ i : Fin (k + 4), f' i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
      have h2 := hsum
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h2
      simpa only [f_pre, fM, fL, add_assoc] using h2
    obtain ⟨g, hdiag, hskew, hrow, hnorm⟩ := n_functional_dual_split hX (k + 4) f' hsum'
    have hrowM : fM + fL = ∑ j : Fin (k + 3), g (Fin.last (k + 3)) j.castSucc := by
      have h := hrow (Fin.last (k + 3))
      simp only [f', Fin.snoc_last] at h
      rw [Fin.sum_univ_castSucc, hdiag (Fin.last (k + 3)), add_zero] at h
      exact h
    have hnormM : ‖fM + fL‖ = ∑ j : Fin (k + 3), ‖g (Fin.last (k + 3)) j.castSucc‖ := by
      have h := hnorm (Fin.last (k + 3))
      simp only [f', Fin.snoc_last] at h
      rw [Fin.sum_univ_castSucc, hdiag (Fin.last (k + 3)), norm_zero, add_zero] at h
      exact h
    let A : StrongDual ℝ X := g (Fin.last (k + 3)) 0
    let B : StrongDual ℝ X := ∑ l : Fin (k + 2), g (Fin.last (k + 3)) l.succ.castSucc
    have hAB_eq : A + B = fM + fL := by
      rw [hrowM, Fin.sum_univ_succ]
      rfl
    have hAB_norm_mid : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
    have hB_norm_le : ‖B‖ ≤ ∑ l : Fin (k + 2), ‖g (Fin.last (k + 3)) l.succ.castSucc‖ :=
      norm_sum_le _ _
    have hAB_norm_eq :
        ‖A‖ + ∑ l : Fin (k + 2), ‖g (Fin.last (k + 3)) l.succ.castSucc‖ = ‖A + B‖ := by
      rw [hAB_eq, hnormM]
      conv_rhs => rw [Fin.sum_univ_succ]
      rfl
    have hAB_norm : ‖A + B‖ = ‖A‖ + ‖B‖ := by linarith
    have hB_norm : ‖B‖ = ∑ l : Fin (k + 2), ‖g (Fin.last (k + 3)) l.succ.castSucc‖ := by linarith
    let f4 : Fin 4 → StrongDual ℝ X := ![A, B, -fM, -fL]
    have hsum4 : ∑ i : Fin 4, f4 i = 0 := by
      rw [Fin.sum_univ_four]
      dsimp [f4]
      rw [show A + B + -fM + -fL = (A + B) - (fM + fL) by abel, hAB_eq, sub_self]
    obtain ⟨h, h_diag, h_skew, h_row, h_norm⟩ := four_functional_dual_split hX f4 hsum4
    have h01 : h 0 1 = 0 :=
      four_split_zero_of_norm_add_eq f4 h h_diag h_skew h_row h_norm (by
        simpa only [f4, Matrix.cons_val_zero, Matrix.cons_val_one] using hAB_norm)
    have h10 : h 1 0 = 0 := by rw [h_skew, h01, neg_zero]
    have hA_eq : A = h 0 2 + h 0 3 := by
      have h0 := h_row 0
      rw [Fin.sum_univ_four, h_diag 0, h01] at h0
      simpa [f4] using h0
    have hA_norm : ‖A‖ = ‖h 0 2‖ + ‖h 0 3‖ := by
      have h0 := h_norm 0
      rw [Fin.sum_univ_four, h_diag 0, h01, norm_zero] at h0
      simpa [f4] using h0
    have hB_eq : B = h 1 2 + h 1 3 := by
      have h1 := h_row 1
      rw [Fin.sum_univ_four, h_diag 1, h10] at h1
      simpa [f4] using h1
    have hB_norm_split : ‖B‖ = ‖h 1 2‖ + ‖h 1 3‖ := by
      have h1 := h_norm 1
      rw [Fin.sum_univ_four, h_diag 1, h10, norm_zero] at h1
      simpa [f4] using h1
    have hfM_eq : fM = h 0 2 + h 1 2 - h 2 3 := by
      have h2 := h_row 2
      rw [Fin.sum_univ_four, h_diag 2, h_skew 0 2, h_skew 1 2] at h2
      have hf2 : f4 2 = -fM := rfl
      rw [hf2] at h2
      calc fM = -(-fM) := (neg_neg _).symm
        _ = -(-h 0 2 + -h 1 2 + 0 + h 2 3) := by rw [h2]
        _ = h 0 2 + h 1 2 - h 2 3 := by abel
    have hfM_norm : ‖fM‖ = ‖h 0 2‖ + ‖h 1 2‖ + ‖h 2 3‖ := by
      have h2 := h_norm 2
      rw [Fin.sum_univ_four, h_diag 2, h_skew 0 2, h_skew 1 2, norm_neg, norm_neg, norm_zero] at h2
      have hf2 : ‖f4 2‖ = ‖fM‖ := norm_neg _
      rw [hf2] at h2
      linarith
    have hfL_eq : fL = h 0 3 + h 1 3 + h 2 3 := by
      have h3 := h_row 3
      rw [Fin.sum_univ_four, h_diag 3, h_skew 0 3, h_skew 1 3, h_skew 2 3] at h3
      have hf3 : f4 3 = -fL := rfl
      rw [hf3] at h3
      calc fL = -(-fL) := (neg_neg _).symm
        _ = -(-h 0 3 + -h 1 3 + -h 2 3 + 0) := by rw [h3]
        _ = h 0 3 + h 1 3 + h 2 3 := by abel
    have hfL_norm : ‖fL‖ = ‖h 0 3‖ + ‖h 1 3‖ + ‖h 2 3‖ := by
      have h3 := h_norm 3
      rw [Fin.sum_univ_four, h_diag 3, h_skew 0 3, h_skew 1 3, h_skew 2 3,
        norm_neg, norm_neg, norm_neg, norm_zero] at h3
      have hf3 : ‖f4 3‖ = ‖fL‖ := norm_neg _
      rw [hf3] at h3
      linarith
    let a_sub : Fin (k + 2) → StrongDual ℝ X := fun l ↦ g (Fin.last (k + 3)) l.succ.castSucc
    let b_sub : Fin 2 → StrongDual ℝ X := ![h 1 2, h 1 3]
    have hsub_eq : ∑ l, a_sub l = ∑ r, b_sub r := by
      rw [Fin.sum_univ_two]
      exact hB_eq
    have hsub_ha : ‖∑ l, a_sub l‖ = ∑ l, ‖a_sub l‖ := hB_norm
    have hsub_hb : ‖∑ r, b_sub r‖ = ∑ r, ‖b_sub r‖ := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖h 1 2 + h 1 3‖ = ‖h 1 2‖ + ‖h 1 3‖
      rw [← hB_eq, hB_norm_split]
    obtain ⟨c, hc_row, hc_col, hc_row_norm, hc_col_norm⟩ :=
      fin_by_two_norm_refinement hX a_sub b_sub hsub_eq hsub_ha hsub_hb
    let u : Fin (k + 3) → Fin 2 → StrongDual ℝ X :=
      Fin.cons (fun j : Fin 2 ↦ if j = 0 then h 0 2 else h 0 3) c
    have hu_sum : ∀ i : Fin (k + 3), u i 0 + u i 1 = g (Fin.last (k + 3)) i.castSucc := by
      intro i
      refine Fin.cases ?_ (fun l ↦ ?_) i
      · simp [u, A, hA_eq]
      · simpa only [u, Fin.cons_succ, a_sub, Fin.sum_univ_two] using (hc_row l).symm
    have hu_norm :
        ∀ i : Fin (k + 3), ‖u i 0‖ + ‖u i 1‖ = ‖g (Fin.last (k + 3)) i.castSucc‖ := by
      intro i
      refine Fin.cases ?_ (fun l ↦ ?_) i
      · simp [u, A, hA_norm]
      · simpa only [u, Fin.cons_succ, a_sub, Fin.sum_univ_two] using (hc_row_norm l).symm
    have hu_col0 : ∑ i : Fin (k + 3), u i 0 = h 0 2 + h 1 2 := by
      rw [Fin.sum_univ_succ]
      simp only [u, Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
      have hc0 := hc_col 0
      change h 1 2 = ∑ i, c i 0 at hc0
      rw [hc0]
    have hu_col1 : ∑ i : Fin (k + 3), u i 1 = h 0 3 + h 1 3 := by
      rw [Fin.sum_univ_succ]
      simp only [u, Fin.cons_zero, Fin.cons_succ, one_ne_zero, ↓reduceIte]
      have hc1 := hc_col 1
      change h 1 3 = ∑ i, c i 1 at hc1
      rw [hc1]
    have hu_col0_norm : ∑ i : Fin (k + 3), ‖u i 0‖ = ‖h 0 2‖ + ‖h 1 2‖ := by
      rw [Fin.sum_univ_succ]
      simp only [u, Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
      have hc0 := hc_col_norm 0
      change ‖h 1 2‖ = ∑ i, ‖c i 0‖ at hc0
      rw [hc0]
    have hu_col1_norm : ∑ i : Fin (k + 3), ‖u i 1‖ = ‖h 0 3‖ + ‖h 1 3‖ := by
      rw [Fin.sum_univ_succ]
      simp only [u, Fin.cons_zero, Fin.cons_succ, one_ne_zero, ↓reduceIte]
      have hc1 := hc_col_norm 1
      change ‖h 1 3‖ = ∑ i, ‖c i 1‖ at hc1
      rw [hc1]
    have hrow_pre : ∀ i : Fin (k + 3), f i.castSucc.castSucc = ∑ j, g i.castSucc j := fun i ↦ by
      have hi := hrow i.castSucc
      simpa only [f', Fin.snoc_castSucc] using hi
    have hnorm_pre : ∀ i : Fin (k + 3), ‖f i.castSucc.castSucc‖ = ∑ j, ‖g i.castSucc j‖ :=
        fun i ↦ by
      have hi := hnorm i.castSucc
      simpa only [f', Fin.snoc_castSucc] using hi
    exact assemble_split_matrix (k + 3) f g hdiag hskew hrow_pre hnorm_pre u (h 2 3)
      hu_sum hu_norm (by rw [hu_col0]; exact hfM_eq) (by rw [hu_col0_norm]; exact hfM_norm)
      (by rw [hu_col1]; exact hfL_eq) (by rw [hu_col1_norm]; exact hfL_norm)

/-- Lindenstrauss's 4-to-`n` theorem: if a real normed space `X` satisfies the almost 4-ball
intersection property, then it satisfies the almost `(n, 2)`-ball intersection property for every
`n : ℕ`. -/
theorem forall_hasAlmostBallIntersectionProperty_of_hasAlmostFourBallIntersectionProperty
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : CompactExtension.HasAlmostFourBallIntersectionProperty X) :
    ∀ n : ℕ, CompactExtension.HasAlmostBallIntersectionProperty X n := by
  intro n
  rw [CompactExtension.hasAlmostBallIntersectionProperty_iff_dual]
  intro x r hr hpair f hsum
  obtain ⟨g, _, hskew, hrow, hnorm⟩ := n_functional_dual_split hX n f hsum
  have h2_lhs : 2 * ∑ i : Fin n, f i (x i) =
      ∑ i : Fin n, ∑ j : Fin n, g i j (x i - x j) := by
    have hA : ∑ i : Fin n, f i (x i) = ∑ i : Fin n, ∑ j : Fin n, g i j (x i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrow i, sum_apply]
    have hB : ∑ i : Fin n, f i (x i) = -(∑ i : Fin n, ∑ j : Fin n, g i j (x j)) := by
      rw [hA, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hskew i j, neg_apply]
    calc 2 * ∑ i, f i (x i)
      _ = ∑ i, f i (x i) + ∑ i, f i (x i) := two_mul _
      _ = (∑ i, ∑ j, g i j (x i)) - (∑ i, ∑ j, g i j (x j)) := by
        rw [sub_eq_add_neg]
        exact congrArg₂ (· + ·) hA hB
      _ = ∑ i, ∑ j, (g i j (x i) - g i j (x j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_sub_distrib]
      _ = ∑ i, ∑ j, g i j (x i - x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sub]
  have h2_rhs : ∑ i : Fin n, ∑ j : Fin n, ‖g i j‖ * (r i + r j) =
      2 * ∑ i : Fin n, r i * ‖f i‖ := by
    have hA : ∑ i : Fin n, ∑ j : Fin n, ‖g i j‖ * r i = ∑ i : Fin n, r i * ‖f i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← hnorm i, mul_comm]
    have hB : ∑ i : Fin n, ∑ j : Fin n, ‖g i j‖ * r j = ∑ i : Fin n, r i * ‖f i‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : (∑ i : Fin n, ‖g i j‖) = ‖f j‖ := by
        rw [hnorm j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hskew i j, norm_neg]
      rw [← Finset.sum_mul, hsym, mul_comm]
    calc ∑ i, ∑ j, ‖g i j‖ * (r i + r j)
      _ = (∑ i, ∑ j, ‖g i j‖ * r i) + (∑ i, ∑ j, ‖g i j‖ * r j) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      _ = 2 * ∑ i, r i * ‖f i‖ := by rw [hA, hB, two_mul]
  have hbound : ∑ i : Fin n, ∑ j : Fin n, g i j (x i - x j) ≤
      ∑ i : Fin n, ∑ j : Fin n, ‖g i j‖ * (r i + r j) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc g i j (x i - x j)
      _ ≤ ‖g i j (x i - x j)‖ := Real.le_norm_self _
      _ ≤ ‖g i j‖ * ‖x i - x j‖ := (g i j).le_opNorm _
      _ ≤ ‖g i j‖ * (r i + r j) := mul_le_mul_of_nonneg_left (hpair i j) (norm_nonneg _)
  linarith

end DualSplitting

end PaperLib.Analysis.L1Predual
