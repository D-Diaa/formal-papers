module

public import PaperLib.AlgebraicGeometry.Noncommutative.PointStack.Basic
public import PaperLib.AlgebraicGeometry.Moduli.CoarseSpace

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Category.Ring.Instances
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Connected-Graded Point Schemes, Coarse Moduli Spaces, and Witnesses

Continuing `PointStack/Basic.lean`, in the connected-graded setting (`[Subsingleton Q]` /
`[Unique Q]`): (1) `weakPointScheme` and `strongPointScheme` coincide, the vertex-torus stabilizer
is the diagonal subgroup, and the rigidified `𝔾_m^d`-action is free; (2) the glued point scheme
`Γ_{A, d}` (`connectedPointScheme`) is a categorical and `isSpecAlgClosedField`-coarse moduli space;
and (3) `[Nontrivial]` witnesses prove non-vacuity and sharpness.

## Main declarations

* `TauCeti.AlgebraicGeometry.inOpenOpens_eq_outOpenOpens_of_subsingleton`,
  `TauCeti.AlgebraicGeometry.weakPointScheme_eq_strongPointScheme_of_subsingleton`,
  `TauCeti.AlgebraicGeometry.stabilizer_strongPointScheme_eq_diagonal`,
  `TauCeti.AlgebraicGeometry.rigidTorusPresheaf`, `TauCeti.AlgebraicGeometry.rigidTorusToFull`,
  `TauCeti.AlgebraicGeometry.instPresheafActionRigidStrongPointScheme`,
  `TauCeti.AlgebraicGeometry.isFreeAction_rigidTorus_strongPointScheme`.
* `TauCeti.AlgebraicGeometry.ConnLoop`, `TauCeti.AlgebraicGeometry.ConnChartIdx`,
  `TauCeti.AlgebraicGeometry.connChartIdeal`, `TauCeti.AlgebraicGeometry.ConnChartAlg`,
  `TauCeti.AlgebraicGeometry.connOverlapElem`, `TauCeti.AlgebraicGeometry.ConnOverlapAlg`,
  `TauCeti.AlgebraicGeometry.connTransitionHom`, `TauCeti.AlgebraicGeometry.connTransitionAlgEquiv`,
  `TauCeti.AlgebraicGeometry.connectedPointGlueData`,
  `TauCeti.AlgebraicGeometry.connectedPointScheme`,
  `TauCeti.AlgebraicGeometry.connectedPointToSpec`, `TauCeti.AlgebraicGeometry.connectedChartι`,
  `TauCeti.AlgebraicGeometry.strongPointToConnected`,
  `TauCeti.AlgebraicGeometry.strongPointToConnected_smul`,
  `TauCeti.AlgebraicGeometry.connectedPointQuotientToScheme`,
  `TauCeti.AlgebraicGeometry.isCategoricalModuli_connectedPointQuotientToScheme`,
  `TauCeti.AlgebraicGeometry.bijective_connectedPointQuotientToScheme_spec_field`,
  `TauCeti.AlgebraicGeometry.isCoarseModuli_connectedPointQuotientToScheme`.
* `TauCeti.AlgebraicGeometry.nontrivial_strongPointLocus_twoLoop`,
  `TauCeti.AlgebraicGeometry.nonempty_connectedPointScheme_twoLoop`,
  `TauCeti.AlgebraicGeometry.weakPointLocus_ne_strongPointLocus_witness`,
  `TauCeti.AlgebraicGeometry.not_isFreeAction_fullTorus_strongPointScheme_twoLoop`.
-/

public section

open CategoryTheory Limits Opposite Bicategory _root_.AlgebraicGeometry TauCeti TauCeti.PathAlgebra

universe u v w

namespace TauCeti.AlgebraicGeometry
open PaperLib.CategoryTheory (IsCategoricalModuli IsCoarseModuli)
open PaperLib.AlgebraicGeometry

/-! ### 1. Connected-Graded Point Schemes, Stabilizers, and Rigidified Torus Action -/

section ConnectedGraded

variable (k : Type u) [CommRing k] (Q : Type u) [Quiver.{u} Q]

/-- Over `[Subsingleton Q]`, incoming and outgoing non-vanishing opens coincide. -/
theorem inOpenOpens_eq_outOpenOpens_of_subsingleton [Subsingleton Q] (d : ℕ) :
    inOpenOpens k Q d = outOpenOpens k Q d := by
  have heta : ∀ (T : Scheme.{u}) (f : T ⟶ auxRepScheme k Q d),
      f = ringHomToRepHom k Q (MvPolynomial.eval₂Hom ((repHomToRingHom k Q f).comp MvPolynomial.C)
        (fun v ↦ repHomToRingHom k Q f (MvPolynomial.X v))) := fun T f ↦ by
    have hφ : MvPolynomial.eval₂Hom ((repHomToRingHom k Q f).comp MvPolynomial.C)
        (fun v ↦ repHomToRingHom k Q f (MvPolynomial.X v)) = repHomToRingHom k Q f := by
      apply MvPolynomial.ringHom_ext' <;> [ext r; intro v] <;> simp
    rw [hφ, ringHomToRepHom_repHomToRingHom]
  have hsub : ∀ U V : (auxRepScheme k Q d).Opens,
      Set.range U.ι ⊆ (V : Set (auxRepScheme k Q d)) → U ≤ V := fun U V h x hx ↦ by
    simpa [Scheme.Opens.range_ι] using h ⟨⟨x, hx⟩, rfl⟩
  apply le_antisymm
  · let U := inOpenOpens k Q d; refine hsub U (outOpenOpens k Q d) ?_
    rw [heta U U.ι, range_subset_outOpenOpens_iff]
    have hin : IsIncomingBasicOpenCover (fun v ↦ repHomToRingHom k Q U.ι (MvPolynomial.X v)) :=
      (range_subset_inOpenOpens_iff k Q _ _).mp (by rw [← heta U U.ι, Scheme.Opens.range_ι])
    intro m j x; obtain ⟨s, a, hx⟩ := hin m j x; cases Subsingleton.elim s j; exact ⟨j, a, hx⟩
  · let U := outOpenOpens k Q d; refine hsub U (inOpenOpens k Q d) ?_
    rw [heta U U.ι, range_subset_inOpenOpens_iff]
    have hout : IsOutgoingBasicOpenCover (fun v ↦ repHomToRingHom k Q U.ι (MvPolynomial.X v)) :=
      (range_subset_outOpenOpens_iff k Q _ _).mp (by rw [← heta U U.ι, Scheme.Opens.range_ι])
    intro m j x; obtain ⟨t, a, hx⟩ := hout m j x; cases Subsingleton.elim t j; exact ⟨j, a, hx⟩

/-- Over `[Subsingleton Q]`, `weakPointScheme` and `strongPointScheme` coincide. -/
theorem weakPointScheme_eq_strongPointScheme_of_subsingleton [Subsingleton Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    weakPointScheme k Q I d = strongPointScheme k Q I d := by
  rw [weakPointScheme_def, strongPointScheme_def,
    ← inOpenOpens_eq_outOpenOpens_of_subsingleton k Q d, inf_idem]

private theorem isUnit_basicOpen_self {T : Scheme.{u}} (r : Γ(T, ⊤)) :
    IsUnit ((T.basicOpen r).ι.appTop r) := by
  have htop : (T.basicOpen r).ι ⁻¹ᵁ T.basicOpen r = ⊤ := top_unique fun y _ ↦ y.2
  rw [Scheme.preimage_basicOpen_top] at htop
  exact (isUnit_map_iff ((T.basicOpen r : Scheme.{u}).presheaf.mapIso (eqToIso htop).op).hom.hom
    _).mp ((T.basicOpen r : Scheme.{u}).toRingedSpace.isUnit_res_basicOpen
      ((T.basicOpen r).ι.appTop r))

/-- Over `[Subsingleton Q]`, the stabilizer of any `T`-point of `strongPointScheme k Q I d` under
`torusPresheaf (AuxiliaryQuiver Q d)` is the diagonal subgroup. -/
theorem stabilizer_strongPointScheme_eq_diagonal [Subsingleton Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) {T : Scheme.{u}}
    (f : T ⟶ strongPointScheme k Q I d) (g : (torusPresheaf (AuxiliaryQuiver Q d)).obj (op T)) :
    g ∈ PresheafAction.stabilizer (torusPresheaf (AuxiliaryQuiver Q d))
      (yoneda.obj (strongPointScheme k Q I d)) (op T) f ↔
      ∀ u w : AuxiliaryQuiver Q d, g u = g w := by
  rw [PresheafAction.mem_stabilizer_iff]
  let gf : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ := g
  refine ⟨fun hgf u w ↦ ?_, fun hdiag ↦ relOpenHom_ext k Q (relOpenBase_smul_strong k Q gf f) ?_⟩
  · have hsc : torusScale gf (relOpenCoords k Q f) = relOpenCoords k Q f := by
      rw [← relOpenCoords_smul_strong k Q gf f, hgf]
    have hin : IsIncomingBasicOpenCover (relOpenCoords k Q f) :=
      (range_subset_inOpenOpens_iff k Q _ _).mp fun _ hy ↦ (range_relOpen_subset k Q f hy).1
    have hstep : ∀ (m : Fin d) (s : Q),
        gf (auxVertex m.succ s) = gf (auxVertex m.castSucc s) := fun m s ↦ by
      apply Units.ext; refine T.IsSheaf.section_ext fun x _ ↦ ?_
      obtain ⟨s', a, hx⟩ := hin m s x; cases Subsingleton.elim s' s
      let r0 : Γ(T, ⊤) := relOpenCoords k Q f (auxArrowVar m a); let V := T.basicOpen r0
      let g1 : Γ(T, ⊤)ˣ := gf (auxVertex m.succ s); let g0 : Γ(T, ⊤)ˣ := gf (auxVertex m.castSucc s)
      have heq : V.ι.appTop (g1.val * r0 * g0.inv) = V.ι.appTop r0 :=
        congrArg V.ι.appTop (congrFun hsc (auxArrowVar m a))
      have hmul : V.ι.appTop g1.val * V.ι.appTop r0 = V.ι.appTop g0.val * V.ι.appTop r0 := by
        have hinv : V.ι.appTop g0.inv * V.ι.appTop g0.val = 1 := by
          rw [← map_mul, g0.inv_val, map_one]
        calc V.ι.appTop g1.val * V.ι.appTop r0
            = V.ι.appTop (g1.val * r0 * g0.inv) * V.ι.appTop g0.val := by
              rw [map_mul, map_mul, mul_assoc, hinv, mul_one]
          _ = V.ι.appTop g0.val * V.ι.appTop r0 := by rw [heq, mul_comm]
      exact ⟨V.ι ''ᵁ ⊤, le_top, V.ι_image_top.symm ▸ hx,
        (isUnit_basicOpen_self r0).mul_right_cancel hmul⟩
    have hlev : ∀ (n : ℕ) (hn : n ≤ d) (s : Q),
        gf (auxVertex ⟨n, Nat.lt_succ_of_le hn⟩ s) = gf (auxVertex 0 s) := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ih => intro hn s; exact (hstep ⟨n, hn⟩ s).trans (ih (Nat.le_of_succ_le hn) s)
    cases u with | mk lu su =>
    cases w with | mk lw sw =>
    cases Subsingleton.elim sw su
    exact (hlev lu.val (Nat.le_of_lt_succ lu.isLt) su).trans
      (hlev lw.val (Nat.le_of_lt_succ lw.isLt) su).symm
  · rw [relOpenCoords_smul_strong k Q gf f]; funext v; rw [torusScale_val]
    let u0 : Γ(T, ⊤)ˣ := gf (auxVertex v.step.castSucc v.src)
    have hdiag' : gf (auxVertex v.step.succ v.tgt) = u0 := hdiag _ _
    rw [hdiag']
    change u0.val * relOpenCoords k Q f v * u0.inv = relOpenCoords k Q f v
    rw [mul_comm u0.val, mul_assoc, u0.val_inv, mul_one]

/-- Rigidified `d`-dimensional torus presheaf `𝔾_m^d` normalizing level `0` to `1`. -/
noncomputable abbrev rigidTorusPresheaf (d : ℕ) : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u} :=
  torusPresheaf (ULift.{u} (Fin d))

/-- Inclusion of `rigidTorusPresheaf d` into `torusPresheaf (AuxiliaryQuiver Q d)` via cumulative
products `λ ↦ (v ↦ ∏_{m < v.level} λ_m)`. -/
@[expose] noncomputable def rigidTorusToFull (d : ℕ) :
    rigidTorusPresheaf.{u} d ⟶ torusPresheaf (AuxiliaryQuiver Q d) where
  app _ := GrpCat.ofHom
    { toFun := fun lam v ↦ ∏ m ∈ Finset.univ.filter (fun m : Fin d ↦ m.val < v.level.val),
        lam (ULift.up m)
      map_one' := funext fun _ ↦ Finset.prod_eq_one fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ Finset.prod_mul_distrib }
  naturality {_ _} h := GrpCat.hom_ext <| MonoidHom.ext fun lam ↦ funext fun v ↦ by
    change (∏ m ∈ Finset.univ.filter (fun m : Fin d ↦ m.val < v.level.val),
        (Units.map h.unop.appTop.hom.toMonoidHom) (lam (ULift.up m))) =
      (Units.map h.unop.appTop.hom.toMonoidHom)
        (∏ m ∈ Finset.univ.filter (fun m : Fin d ↦ m.val < v.level.val), lam (ULift.up m))
    exact (map_prod (Units.map h.unop.appTop.hom.toMonoidHom) (fun m : Fin d ↦ lam (ULift.up m))
      (Finset.univ.filter (fun m : Fin d ↦ m.val < v.level.val))).symm

/-- Induced `rigidTorusPresheaf d` action on `strongPointScheme k Q I d`. -/
noncomputable instance instPresheafActionRigidStrongPointScheme [Finite Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    PresheafAction (rigidTorusPresheaf d) (yoneda.obj (strongPointScheme k Q I d)) where
  mulAction T :=
    { smul := fun lam f ↦ PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (strongPointScheme k Q I d)) (((rigidTorusToFull Q d).app T).hom lam) f
      one_smul := fun f ↦ by
        change PresheafAction.smul (((rigidTorusToFull Q d).app T).hom 1) f = f
        rw [map_one, PresheafAction.one_smul]
      mul_smul := fun g₁ g₂ f ↦ by
        change PresheafAction.smul (((rigidTorusToFull Q d).app T).hom (g₁ * g₂)) f = _
        rw [map_mul, PresheafAction.mul_smul]; rfl }
  map_smul {T₁ T₂} h g f := by
    have hnat : ((torusPresheaf (AuxiliaryQuiver Q d)).map h).hom
        (((rigidTorusToFull Q d).app T₁).hom g) =
        ((rigidTorusToFull Q d).app T₂).hom (((rigidTorusPresheaf d).map h).hom g) :=
      (ConcreteCategory.congr_hom ((rigidTorusToFull Q d).naturality h) g).symm
    change (yoneda.obj (strongPointScheme k Q I d)).map h
        (PresheafAction.smul (((rigidTorusToFull Q d).app T₁).hom g) f) = _
    rw [PresheafAction.map_smul_apply, hnat]; rfl

/-- When `[Unique Q]`, the rigidified `𝔾_m^d`-action on `strongPointScheme k Q I d` is free. -/
theorem isFreeAction_rigidTorus_strongPointScheme [Unique Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    IsFreeAction (rigidTorusPresheaf d) (yoneda.obj (strongPointScheme k Q I d)) := by
  intro T lam f hfix; rcases T with ⟨T₀⟩
  let gfull : AuxiliaryQuiver Q d → Γ(T₀, ⊤)ˣ := ((rigidTorusToFull Q d).app (op T₀)).hom lam
  have hgfull : ∀ v : AuxiliaryQuiver Q d,
      gfull v = ∏ m ∈ Finset.univ.filter (fun m : Fin d ↦ m.val < v.level.val), lam (ULift.up m) :=
    fun _ ↦ rfl
  have hdiag := (stabilizer_strongPointScheme_eq_diagonal k Q I d f gfull).mp hfix
  have h0 : gfull (auxVertex 0 default) = 1 := by
    rw [hgfull, auxVertex_level]
    exact Finset.prod_eq_one fun m hm ↦ absurd (Finset.mem_filter.mp hm).2 (Nat.not_lt_zero _)
  funext ⟨⟨m, hm⟩⟩
  have hsucc : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1), lam (ULift.up i)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), lam (ULift.up i)) *
        lam (ULift.up ⟨m, hm⟩) := by
    have hsub : Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin d ↦ i.val < m)) := by
      ext ⟨i, _⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
        Fin.mk.injEq]; omega
    rw [hsub, Finset.prod_insert (by simp), mul_comm]
  have hp1 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), lam (ULift.up i)) = 1 := by
    have h1 := (hdiag (auxVertex ⟨m, by omega⟩ default) (auxVertex 0 default)).trans h0
    rwa [hgfull, auxVertex_level] at h1
  have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1), lam (ULift.up i)) = 1 := by
    have h2 := (hdiag (auxVertex ⟨m + 1, by omega⟩ default) (auxVertex 0 default)).trans h0
    rwa [hgfull, auxVertex_level] at h2
  rwa [hsucc, hp1, one_mul] at hp2

end ConnectedGraded

/-! ### 2. Glued Scheme `Γ_{A, d}` and Coarse Moduli Property -/

section ConnectedModuli

variable (k : Type u) [CommRing k] (Q : Type u) [Quiver.{u} Q] [Unique Q]

/-- Loop arrow type `(default : Q) ⟶ default` on `[Unique Q]`. -/
abbrev ConnLoop : Type u := (default : Q) ⟶ default

/-- Chart index type `Fin d → ConnLoop Q` selecting one non-vanishing arrow per step. -/
abbrev ConnChartIdx (d : ℕ) : Type u := Fin d → ConnLoop Q

/-- Affine chart ideal normalizing `X_{m, α m} = 1` on `MvPolynomial (AuxArrowVar Q d) k`. -/
@[expose] noncomputable def connChartIdeal (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α : ConnChartIdx Q d) : Ideal (MvPolynomial (AuxArrowVar Q d) k) :=
  multilinIdeal k Q d I ⊔
    Ideal.span {p | ∃ m : Fin d, p = MvPolynomial.X (auxArrowVar m (α m)) - 1}

/-- Coordinate `k`-algebra of the `α`-th chart of `Γ_{A, d}`. -/
abbrev ConnChartAlg (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (α : ConnChartIdx Q d) : Type u :=
  MvPolynomial (AuxArrowVar Q d) k ⧸ connChartIdeal k Q I d α

private theorem chartVar_self_eq_one {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α : ConnChartIdx Q d) (m : Fin d) :
    (Ideal.Quotient.mk (connChartIdeal k Q I d α)) (MvPolynomial.X (auxArrowVar m (α m))) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨m, rfl⟩)

private theorem eval₂Hom_connChartIdeal_eq_zero {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α : ConnChartIdx Q d) {R : Type*} [CommRing R] (c : k →+* R) (u : AuxArrowVar Q d → R)
    (hI : ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c u p = 0)
    (h1 : ∀ m : Fin d, u (auxArrowVar m (α m)) = 1) :
    ∀ p ∈ connChartIdeal k Q I d α, MvPolynomial.eval₂Hom c u p = 0 := fun p hp ↦ by
  rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩; rw [map_add, hI p₁ hp₁, zero_add]
  have hsp : ∀ q ∈ Ideal.span {p : MvPolynomial (AuxArrowVar Q d) k |
      ∃ m : Fin d, p = MvPolynomial.X (auxArrowVar m (α m)) - 1},
      MvPolynomial.eval₂Hom c u q = 0 := fun q hq ↦ by
    induction hq using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨m, rfl⟩ := hx; rw [map_sub, MvPolynomial.eval₂Hom_X', map_one, h1, sub_self]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul _ _ _ ih => rw [smul_eq_mul, map_mul, ih, mul_zero]
  exact hsp p₂ hp₂

/-- Overlap denominator `∏_{m : Fin d} X_{m, β m}` inside `ConnChartAlg k Q I d α`. -/
@[expose] noncomputable def connOverlapElem (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β : ConnChartIdx Q d) : ConnChartAlg k Q I d α :=
  ∏ m : Fin d, Ideal.Quotient.mk (connChartIdeal k Q I d α) (MvPolynomial.X (auxArrowVar m (β m)))

private theorem connOverlapElem_self {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α : ConnChartIdx Q d) : connOverlapElem k Q I d α α = 1 :=
  Finset.prod_eq_one fun m _ ↦ chartVar_self_eq_one k Q α m

/-- Coordinate `k`-algebra of the overlap of charts `α` and `β`, read in chart `α`. -/
abbrev ConnOverlapAlg (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β : ConnChartIdx Q d) : Type u := Localization.Away (connOverlapElem k Q I d α β)

/-- Normalized points over `R` in chart `α`. -/
abbrev ConnChartPoint (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (α : ConnChartIdx Q d)
    (R : Type u) [CommRing R] [Algebra k R] : Type u :=
  {u : AuxArrowVar Q d → R // (∀ p ∈ multilinIdeal k Q d I, MvPolynomial.aeval u p = 0) ∧
    ∀ m : Fin d, u (auxArrowVar m (α m)) = 1}

private noncomputable def connChartHomEquiv {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α : ConnChartIdx Q d) (R : Type u) [CommRing R] [Algebra k R] :
    (ConnChartAlg k Q I d α →ₐ[k] R) ≃ ConnChartPoint k Q I d α R where
  toFun φ :=
    let u : AuxArrowVar Q d → R := fun v ↦ φ (Ideal.Quotient.mk _ (MvPolynomial.X v))
    have haeval : MvPolynomial.aeval u = φ.comp (Ideal.Quotient.mkₐ k _) := by ext v; simp [u]
    ⟨u, ⟨fun p hp ↦ by
        rw [haeval, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        have hp0 : (Ideal.Quotient.mk (connChartIdeal k Q I d α)) p = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hp)
        rw [hp0, map_zero],
      fun m ↦ by dsimp [u]; rw [chartVar_self_eq_one, map_one]⟩⟩
  invFun u := Ideal.Quotient.liftₐ (connChartIdeal k Q I d α) (MvPolynomial.aeval u.1) fun p hp ↦ by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom]
    exact eval₂Hom_connChartIdeal_eq_zero k Q α (algebraMap k R) u.1
      (fun q hq ↦ by simpa [MvPolynomial.aeval_def] using u.2.1 q hq) u.2.2 p hp
  left_inv φ := AlgHom.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : MvPolynomial.aeval (fun v ↦ φ (Ideal.Quotient.mk _ (MvPolynomial.X v))) =
        φ.comp (Ideal.Quotient.mkₐ k (connChartIdeal k Q I d α)) := by ext v; simp
    exact DFunLike.congr_fun ha p
  right_inv u := Subtype.ext <| funext fun v ↦ MvPolynomial.aeval_X u.1 v

/-- Normalized overlap points in chart `α` where every `u(m, β m)` is a unit in `R`. -/
abbrev ConnOverlapPoint (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β : ConnChartIdx Q d) (R : Type u) [CommRing R] [Algebra k R] : Type u :=
  {u : ConnChartPoint k Q I d α R // ∀ m : Fin d, IsUnit (u.1 (auxArrowVar m (β m)))}

private theorem isUnit_prod_fin_iff {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    IsUnit (∏ m : Fin d, f m) ↔ ∀ m : Fin d, IsUnit (f m) :=
  ⟨fun h m ↦ isUnit_of_dvd_unit (Finset.dvd_prod_of_mem f (Finset.mem_univ m)) h,
   fun h ↦ isUnit_iff_exists_inv.mpr ⟨∏ m : Fin d, ((h m).unit⁻¹).val, by
     rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun m _ ↦ (h m).mul_val_inv⟩⟩

private theorem awayLiftAlgHom_comp {A : Type u} [CommRing A] [Algebra k A] (x : A)
    (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    [IsLocalization.Away x S] {R : Type u} [CommRing R] [Algebra k R] (φ : A →ₐ[k] R)
    (hx : IsUnit (φ x)) :
    (IsLocalization.Away.liftAlgHom (S := S) x hx).comp (IsScalarTower.toAlgHom k A S) = φ :=
  AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq (S := S) x hx a

private noncomputable def connOverlapHomEquiv {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β : ConnChartIdx Q d) (R : Type u) [CommRing R] [Algebra k R] :
    (ConnOverlapAlg k Q I d α β →ₐ[k] R) ≃ ConnOverlapPoint k Q I d α β R where
  toFun ψ :=
    let φ := ψ.comp (IsScalarTower.toAlgHom k (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β))
    have hu : IsUnit (φ (connOverlapElem k Q I d α β)) :=
      (IsLocalization.Away.algebraMap_isUnit (connOverlapElem k Q I d α β)).map ψ
    ⟨connChartHomEquiv k Q α R φ, fun m ↦
      ((isUnit_prod_fin_iff _).mp (by simpa [connOverlapElem, map_prod] using hu)) m⟩
  invFun u :=
    let φ := (connChartHomEquiv k Q α R).symm u.1
    have hu : IsUnit (φ (connOverlapElem k Q I d α β)) := by
      rw [connOverlapElem, map_prod, isUnit_prod_fin_iff]; intro m
      have hm : φ (Ideal.Quotient.mk _ (MvPolynomial.X (auxArrowVar m (β m)))) =
          u.1.1 (auxArrowVar m (β m)) :=
        congrFun (congrArg Subtype.val ((connChartHomEquiv k Q α R).apply_symm_apply u.1)) _
      rw [hm]; exact u.2 m
    IsLocalization.Away.liftAlgHom (connOverlapElem k Q I d α β) (f := φ) hu
  left_inv ψ := IsLocalization.algHom_ext (Submonoid.powers (connOverlapElem k Q I d α β)) <|
    (awayLiftAlgHom_comp k _ _ _ _).trans ((connChartHomEquiv k Q α R).symm_apply_apply _)
  right_inv u := Subtype.ext <| (connChartHomEquiv k Q α R).symm.injective <| by
    rw [Equiv.symm_apply_apply]; exact awayLiftAlgHom_comp k _ _ _ _

private noncomputable def stepGauge {R : Type u} [CommRing R] {d : ℕ} (w : Fin d → Rˣ) :
    AuxiliaryQuiver Q d → Rˣ :=
  fun v ↦ ∏ m ∈ Finset.univ.filter (fun m : Fin d ↦ m.val < v.level.val), w m

omit [Unique Q] in
private theorem torusScale_stepGauge {R : Type u} [CommRing R] {d : ℕ} (w : Fin d → Rˣ)
    (u : AuxArrowVar Q d → R) (v : AuxArrowVar Q d) :
    torusScale (stepGauge Q w) u v = u v * (w v.step).val := by
  rw [torusScale_val]; dsimp only [stepGauge]; simp only [auxVertex_level]
  have hsub : Finset.univ.filter (fun i : Fin d ↦ i.val < v.step.val + 1) =
      insert v.step (Finset.univ.filter (fun i : Fin d ↦ i.val < v.step.val)) := by
    ext ⟨i, _⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
      Fin.ext_iff]; omega
  let P : Rˣ := ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < v.step.val), w i
  have hsucc : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < v.step.succ.val), w i) =
      P * w v.step := by
    change (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < v.step.val + 1), w i) = _
    rw [hsub, Finset.prod_insert (by simp), mul_comm]
  have hcast : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < v.step.castSucc.val), w i) = P :=
    rfl
  rw [hsucc, hcast, Units.val_mul]
  calc (P.val * (w v.step).val) * u v * P.inv = u v * (w v.step).val * (P.val * P.inv) := by ring
    _ = u v * (w v.step).val := by rw [P.val_inv, mul_one]

private noncomputable def rescaleOverlapPoint {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {α β : ConnChartIdx Q d} {R : Type u} [CommRing R] [Algebra k R]
    (u : ConnOverlapPoint k Q I d α β R) : ConnOverlapPoint k Q I d β α R := by
  let w : Fin d → Rˣ := fun m ↦ (u.2 m).unit⁻¹
  let u' : AuxArrowVar Q d → R := torusScale (stepGauge Q w) u.1.1
  have hJ : ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.aeval u' p = 0 := fun p hp ↦ by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom]
    exact eval₂Hom_torusScale_multilinIdeal_eq_zero k Q d (algebraMap k R) (stepGauge Q w) u.1.1
      (fun q hq ↦ by simpa [MvPolynomial.aeval_def] using u.1.2.1 q hq) p hp
  refine ⟨⟨u', hJ, fun m ↦ by
      dsimp only [u']; rw [torusScale_stepGauge]; exact (u.2 m).mul_val_inv⟩, fun m ↦ ?_⟩
  dsimp only [u']; rw [torusScale_stepGauge]
  change IsUnit (u.1.1 (auxArrowVar m (α m)) * (w m).val)
  rw [u.1.2.2 m, one_mul]; exact (w m).isUnit

private theorem rescaleOverlapPoint_val {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {α β : ConnChartIdx Q d} {R : Type u} [CommRing R] [Algebra k R]
    (u : ConnOverlapPoint k Q I d α β R) (v : AuxArrowVar Q d) :
    (rescaleOverlapPoint k Q u).1.1 v = u.1.1 v * ((u.2 v.step).unit⁻¹).val :=
  torusScale_stepGauge Q (fun m ↦ (u.2 m).unit⁻¹) u.1.1 v

/-- Transition `k`-algebra homomorphism `ConnOverlapAlg β α →ₐ[k] ConnOverlapAlg α β`. -/
noncomputable def connTransitionHom (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β : ConnChartIdx Q d) : ConnOverlapAlg k Q I d β α →ₐ[k] ConnOverlapAlg k Q I d α β :=
  (connOverlapHomEquiv k Q β α _).symm
    (rescaleOverlapPoint k Q (connOverlapHomEquiv k Q α β _ (AlgHom.id k _)))

private theorem connOverlapHomEquiv_comp_transition {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β : ConnChartIdx Q d) {R : Type u} [CommRing R] [Algebra k R]
    (ψ : ConnOverlapAlg k Q I d α β →ₐ[k] R) :
    (connOverlapHomEquiv k Q β α R (ψ.comp (connTransitionHom k Q I d α β))).1.1 =
      (rescaleOverlapPoint k Q (connOverlapHomEquiv k Q α β R ψ)).1.1 := by
  have hcomp : (connOverlapHomEquiv k Q β α R (ψ.comp (connTransitionHom k Q I d α β))).1.1 =
      ψ ∘ (connOverlapHomEquiv k Q β α _ (connTransitionHom k Q I d α β)).1.1 := rfl
  rw [hcomp, connTransitionHom, Equiv.apply_symm_apply]; funext v
  let u₀ := connOverlapHomEquiv k Q (I := I) α β (ConnOverlapAlg k Q I d α β) (AlgHom.id k _)
  let uR := connOverlapHomEquiv k Q α β R ψ
  have huR : ∀ w, uR.1.1 w = ψ (u₀.1.1 w) := fun _ ↦ rfl
  change ψ ((rescaleOverlapPoint k Q u₀).1.1 v) = (rescaleOverlapPoint k Q uR).1.1 v
  rw [rescaleOverlapPoint_val, rescaleOverlapPoint_val, map_mul, huR v]
  congr 1; apply (uR.2 v.step).mul_left_cancel
  have hlhs : uR.1.1 (auxArrowVar v.step (β v.step)) * ψ (((u₀.2 v.step).unit⁻¹).val) = 1 := by
    rw [huR, ← map_mul, (u₀.2 v.step).mul_val_inv, map_one]
  exact hlhs.trans (uR.2 v.step).mul_val_inv.symm

private theorem connTransitionHom_self {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α : ConnChartIdx Q d) : connTransitionHom k Q I d α α = AlgHom.id k _ := by
  apply (connOverlapHomEquiv k Q α α _).injective
  refine Subtype.ext <| Subtype.ext <| funext fun v ↦ ?_
  rw [← AlgHom.id_comp (connTransitionHom k Q I d α α), connOverlapHomEquiv_comp_transition]
  let u₀ := connOverlapHomEquiv k Q (I := I) α α (ConnOverlapAlg k Q I d α α) (AlgHom.id k _)
  change (rescaleOverlapPoint k Q u₀).1.1 v = u₀.1.1 v; rw [rescaleOverlapPoint_val]
  have hinv : (((u₀.2 v.step).unit⁻¹).val) = 1 := by
    apply (u₀.2 v.step).mul_left_cancel; rw [(u₀.2 v.step).mul_val_inv, u₀.1.2.2 v.step, mul_one]
  rw [hinv, mul_one]

private theorem connTransitionHom_comp {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β : ConnChartIdx Q d) :
    (connTransitionHom k Q I d α β).comp (connTransitionHom k Q I d β α) = AlgHom.id k _ := by
  apply (connOverlapHomEquiv k Q α β _).injective
  refine Subtype.ext <| Subtype.ext <| funext fun v ↦ ?_
  rw [congrFun (connOverlapHomEquiv_comp_transition k Q β α (connTransitionHom k Q I d α β)) v]
  let u₀ := connOverlapHomEquiv k Q (I := I) α β (ConnOverlapAlg k Q I d α β) (AlgHom.id k _)
  let u₁ := rescaleOverlapPoint k Q u₀
  have hwR : connOverlapHomEquiv k Q β α _ (connTransitionHom k Q I d α β) = u₁ :=
    Subtype.ext <| Subtype.ext <| by
      rw [← AlgHom.id_comp (connTransitionHom k Q I d α β), connOverlapHomEquiv_comp_transition]
  change (rescaleOverlapPoint k Q (connOverlapHomEquiv k Q β α _ _)).1.1 v = u₀.1.1 v
  rw [hwR, rescaleOverlapPoint_val, rescaleOverlapPoint_val]
  have hprod : ((u₀.2 v.step).unit⁻¹).val * ((u₁.2 v.step).unit⁻¹).val = 1 := by
    have hval : u₁.1.1 (auxArrowVar v.step (α v.step)) = ((u₀.2 v.step).unit⁻¹).val := by
      have := rescaleOverlapPoint_val k Q u₀ (auxArrowVar v.step (α v.step))
      rwa [u₀.1.2.2 v.step, one_mul] at this
    rw [← hval]; exact (u₁.2 v.step).mul_val_inv
  rw [mul_assoc, hprod, mul_one]

/-- Transition `k`-algebra isomorphism `ConnOverlapAlg β α ≃ₐ[k] ConnOverlapAlg α β`. -/
noncomputable def connTransitionAlgEquiv (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β : ConnChartIdx Q d) : ConnOverlapAlg k Q I d β α ≃ₐ[k] ConnOverlapAlg k Q I d α β :=
  AlgEquiv.ofAlgHom (connTransitionHom k Q I d α β) (connTransitionHom k Q I d β α)
    (connTransitionHom_comp k Q α β) (connTransitionHom_comp k Q β α)

/-- Triple overlap `k`-algebra read in chart `α`. -/
abbrev ConnTripleAlg (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β γ : ConnChartIdx Q d) : Type u :=
  Localization.Away (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β)
    (connOverlapElem k Q I d α γ))

/-- Normalized triple-overlap points in chart `α`. -/
abbrev ConnTriplePoint (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β γ : ConnChartIdx Q d) (R : Type u) [CommRing R] [Algebra k R] : Type u :=
  {u : ConnOverlapPoint k Q I d α β R // ∀ m : Fin d, IsUnit (u.1.1 (auxArrowVar m (γ m)))}

private noncomputable def connTripleHomEquiv {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β γ : ConnChartIdx Q d) (R : Type u) [CommRing R] [Algebra k R] :
    (ConnTripleAlg k Q I d α β γ →ₐ[k] R) ≃ ConnTriplePoint k Q I d α β γ R where
  toFun η :=
    let ψ := η.comp (IsScalarTower.toAlgHom k (ConnOverlapAlg k Q I d α β)
      (ConnTripleAlg k Q I d α β γ))
    have hu : IsUnit (ψ (algebraMap (ConnChartAlg k Q I d α) _ (connOverlapElem k Q I d α γ))) :=
      (IsLocalization.Away.algebraMap_isUnit _).map η
    ⟨connOverlapHomEquiv k Q α β R ψ, fun m ↦
      ((isUnit_prod_fin_iff _).mp (by simpa [connOverlapElem, map_prod] using hu)) m⟩
  invFun u :=
    let ψ := (connOverlapHomEquiv k Q α β R).symm u.1
    have hu : IsUnit (ψ (algebraMap (ConnChartAlg k Q I d α) _ (connOverlapElem k Q I d α γ))) := by
      dsimp only [connOverlapElem]
      rw [map_prod (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β)),
        map_prod ψ, isUnit_prod_fin_iff]; intro m
      have hm : ψ (algebraMap _ _ (Ideal.Quotient.mk _ (MvPolynomial.X (auxArrowVar m (γ m))))) =
          u.1.1.1 (auxArrowVar m (γ m)) :=
        congrFun (congrArg Subtype.val (congrArg Subtype.val
          ((connOverlapHomEquiv k Q α β R).apply_symm_apply u.1))) (auxArrowVar m (γ m))
      rw [hm]; exact u.2 m
    IsLocalization.Away.liftAlgHom _ (f := ψ) hu
  left_inv η := IsLocalization.algHom_ext
      (Submonoid.powers (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β)
        (connOverlapElem k Q I d α γ))) <|
    (awayLiftAlgHom_comp k _ _ _ _).trans ((connOverlapHomEquiv k Q α β R).symm_apply_apply _)
  right_inv u := Subtype.ext <| (connOverlapHomEquiv k Q α β R).symm.injective <| by
    rw [Equiv.symm_apply_apply]; exact awayLiftAlgHom_comp k _ _ _ _

/-- Second projection `ConnOverlapAlg α γ →ₐ[k] ConnTripleAlg α β γ` on triple overlaps. -/
noncomputable def connTripleInr (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β γ : ConnChartIdx Q d) : ConnOverlapAlg k Q I d α γ →ₐ[k] ConnTripleAlg k Q I d α β γ :=
  let u₀ := connTripleHomEquiv k Q (I := I) α β γ (ConnTripleAlg k Q I d α β γ) (AlgHom.id k _)
  (connOverlapHomEquiv k Q α γ _).symm ⟨u₀.1.1, u₀.2⟩

private theorem connTripleInr_comp {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β γ : ConnChartIdx Q d) :
    (connTripleInr k Q I d α β γ).comp
      (IsScalarTower.toAlgHom k (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α γ)) =
      (IsScalarTower.toAlgHom k (ConnOverlapAlg k Q I d α β) (ConnTripleAlg k Q I d α β γ)).comp
        (IsScalarTower.toAlgHom k (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β)) := by
  apply (connChartHomEquiv k Q α _).injective
  exact Subtype.ext <| funext fun v ↦ congrFun (congrArg Subtype.val (congrArg Subtype.val
    ((connOverlapHomEquiv k Q α γ _).apply_symm_apply _))) v

private theorem connTriple_isPushout {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β γ : ConnChartIdx Q d) :
    IsPushout (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β)))
      (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α γ)))
      (CommRingCat.ofHom (algebraMap (ConnOverlapAlg k Q I d α β) (ConnTripleAlg k Q I d α β γ)))
      (CommRingCat.ofHom (connTripleInr k Q I d α β γ).toRingHom) := by
  have : IsLocalization ((Submonoid.powers (connOverlapElem k Q I d α γ)).map
      (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β)))
      (ConnTripleAlg k Q I d α β γ) := by rw [Submonoid.map_powers]; infer_instance
  exact CommRingCat.isPushout_of_isLocalization _ _
    (RingHom.ext fun a ↦ DFunLike.congr_fun (connTripleInr_comp k Q α β γ) a)
    (Submonoid.powers (connOverlapElem k Q I d α γ))

private noncomputable def rescaleTriplePoint {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {α β γ : ConnChartIdx Q d} {R : Type u} [CommRing R] [Algebra k R]
    (u : ConnTriplePoint k Q I d α β γ R) : ConnTriplePoint k Q I d β γ α R :=
  let u₁ := rescaleOverlapPoint k Q u.1
  ⟨⟨u₁.1, fun m ↦ by rw [rescaleOverlapPoint_val]; exact (u.2 m).mul ((u.1.2 m).unit⁻¹).isUnit⟩,
   u₁.2⟩

private theorem rescaleTriplePoint_val {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {α β γ : ConnChartIdx Q d} {R : Type u} [CommRing R] [Algebra k R]
    (u : ConnTriplePoint k Q I d α β γ R) (v : AuxArrowVar Q d) :
    (rescaleTriplePoint k Q u).1.1.1 v = u.1.1.1 v * ((u.1.2 v.step).unit⁻¹).val :=
  rescaleOverlapPoint_val k Q u.1 v

/-- Cyclic permutation `ConnTripleAlg β γ α →ₐ[k] ConnTripleAlg α β γ` on triple overlaps. -/
noncomputable def connTripleCycle (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β γ : ConnChartIdx Q d) : ConnTripleAlg k Q I d β γ α →ₐ[k] ConnTripleAlg k Q I d α β γ :=
  (connTripleHomEquiv k Q β γ α _).symm
    (rescaleTriplePoint k Q (connTripleHomEquiv k Q (I := I) α β γ _ (AlgHom.id k _)))

private theorem connTripleHomEquiv_comp_cycle {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β γ : ConnChartIdx Q d) {R : Type u} [CommRing R] [Algebra k R]
    (η : ConnTripleAlg k Q I d α β γ →ₐ[k] R) :
    (connTripleHomEquiv k Q β γ α R (η.comp (connTripleCycle k Q I d α β γ))).1.1.1 =
      (rescaleTriplePoint k Q (connTripleHomEquiv k Q α β γ R η)).1.1.1 := by
  have hcomp : (connTripleHomEquiv k Q β γ α R (η.comp (connTripleCycle k Q I d α β γ))).1.1.1 =
      η ∘ (connTripleHomEquiv k Q β γ α _ (connTripleCycle k Q I d α β γ)).1.1.1 := rfl
  rw [hcomp, connTripleCycle, Equiv.apply_symm_apply]; funext v
  let u₀ := connTripleHomEquiv k Q (I := I) α β γ (ConnTripleAlg k Q I d α β γ) (AlgHom.id k _)
  let uR := connTripleHomEquiv k Q α β γ R η
  have huR : ∀ w, uR.1.1.1 w = η (u₀.1.1.1 w) := fun _ ↦ rfl
  change η ((rescaleTriplePoint k Q u₀).1.1.1 v) = (rescaleTriplePoint k Q uR).1.1.1 v
  rw [rescaleTriplePoint_val, rescaleTriplePoint_val, map_mul, huR v]
  congr 1; apply (uR.1.2 v.step).mul_left_cancel
  have hlhs : uR.1.1.1 (auxArrowVar v.step (β v.step)) * η (((u₀.1.2 v.step).unit⁻¹).val) = 1 := by
    rw [huR, ← map_mul, (u₀.1.2 v.step).mul_val_inv, map_one]
  exact hlhs.trans (uR.1.2 v.step).mul_val_inv.symm

private theorem connTripleCycle_comp_inr {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β γ : ConnChartIdx Q d) :
    (connTripleCycle k Q I d α β γ).comp (connTripleInr k Q I d β γ α) =
      (IsScalarTower.toAlgHom k (ConnOverlapAlg k Q I d α β) (ConnTripleAlg k Q I d α β γ)).comp
        (connTransitionHom k Q I d α β) := by
  apply (connOverlapHomEquiv k Q β α _).injective
  refine Subtype.ext <| Subtype.ext <| funext fun v ↦ ?_
  have hinr : (connOverlapHomEquiv k Q β α _ (connTripleInr k Q I d β γ α)).1.1 =
      (connTripleHomEquiv k Q (I := I) β γ α _ (AlgHom.id k _)).1.1.1 :=
    congrArg Subtype.val (congrArg Subtype.val ((connOverlapHomEquiv k Q β α _).apply_symm_apply _))
  have hlhs : (connOverlapHomEquiv k Q β α _
      ((connTripleCycle k Q I d α β γ).comp (connTripleInr k Q I d β γ α))).1.1 v =
      (connTripleHomEquiv k Q β γ α _ (connTripleCycle k Q I d α β γ)).1.1.1 v :=
    congrArg (connTripleCycle k Q I d α β γ) (congrFun hinr v)
  rw [hlhs, ← AlgHom.id_comp (connTripleCycle k Q I d α β γ), connTripleHomEquiv_comp_cycle,
    connOverlapHomEquiv_comp_transition]; rfl

private theorem connTripleCycle_cycle {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β γ : ConnChartIdx Q d) :
    (connTripleCycle k Q I d α β γ).comp
      ((connTripleCycle k Q I d β γ α).comp (connTripleCycle k Q I d γ α β)) = AlgHom.id k _ := by
  apply (connTripleHomEquiv k Q α β γ _).injective
  refine Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun v ↦ ?_
  let c₁ := connTripleCycle k Q I d α β γ; let c₂ := connTripleCycle k Q I d β γ α
  let c₃ := connTripleCycle k Q I d γ α β
  let u₀ := connTripleHomEquiv k Q (I := I) α β γ (ConnTripleAlg k Q I d α β γ) (AlgHom.id k _)
  let u₁ := rescaleTriplePoint k Q u₀; let u₂ := rescaleTriplePoint k Q u₁
  have hw₁ : connTripleHomEquiv k Q β γ α _ c₁ = u₁ :=
    Subtype.ext <| Subtype.ext <| Subtype.ext <| by
      rw [← AlgHom.id_comp c₁, connTripleHomEquiv_comp_cycle]
  have hw₂ : connTripleHomEquiv k Q γ α β _ (c₁.comp c₂) = u₂ :=
    Subtype.ext <| Subtype.ext <| Subtype.ext <| by rw [connTripleHomEquiv_comp_cycle, hw₁]
  have hw₃ : (connTripleHomEquiv k Q α β γ _ (c₁.comp (c₂.comp c₃))).1.1.1 =
      (rescaleTriplePoint k Q u₂).1.1.1 := by
    rw [← AlgHom.comp_assoc, connTripleHomEquiv_comp_cycle, hw₂]
  rw [hw₃]; change (rescaleTriplePoint k Q u₂).1.1.1 v = u₀.1.1.1 v
  rw [rescaleTriplePoint_val, rescaleTriplePoint_val, rescaleTriplePoint_val]; let s := v.step
  have hprod :
      ((u₀.1.2 s).unit⁻¹).val * ((u₁.1.2 s).unit⁻¹).val * ((u₂.1.2 s).unit⁻¹).val = 1 := by
    have hu1a : u₁.1.1.1 (auxArrowVar s (α s)) = ((u₀.1.2 s).unit⁻¹).val := by
      have h0 := rescaleTriplePoint_val k Q u₀ (auxArrowVar s (α s))
      rwa [u₀.1.1.2.2 s, one_mul] at h0
    have hv2 : u₂.1.1.1 (auxArrowVar s (α s)) =
        ((u₀.1.2 s).unit⁻¹).val * ((u₁.1.2 s).unit⁻¹).val := by
      have := rescaleTriplePoint_val k Q u₁ (auxArrowVar s (α s)); rwa [hu1a] at this
    rw [← hv2]; exact (u₂.1.2 s).mul_val_inv
  calc u₀.1.1.1 v * ((u₀.1.2 s).unit⁻¹).val * ((u₁.1.2 s).unit⁻¹).val * ((u₂.1.2 s).unit⁻¹).val
      = u₀.1.1.1 v * (((u₀.1.2 s).unit⁻¹).val * ((u₁.1.2 s).unit⁻¹).val *
          ((u₂.1.2 s).unit⁻¹).val) := by ring
    _ = u₀.1.1.1 v := by rw [hprod, mul_one]

/-- Pullback isomorphism for triple overlaps of `Γ_{A, d}`. -/
noncomputable def connPullbackTripleIso (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β γ : ConnChartIdx Q d) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α)
        (ConnOverlapAlg k Q I d α β))))
      (Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α)
        (ConnOverlapAlg k Q I d α γ)))) ≅ Spec (.of (ConnTripleAlg k Q I d α β γ)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (connTriple_isPushout k Q α β γ)).isoPullback.symm

@[reassoc] private theorem connPullbackTripleIso_inv_fst {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (α β γ : ConnChartIdx Q d) :
    (connPullbackTripleIso k Q I d α β γ).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap (ConnOverlapAlg k Q I d α β)
        (ConnTripleAlg k Q I d α β γ))) := IsPullback.isoPullback_hom_fst _

@[reassoc] private theorem connPullbackTripleIso_inv_snd {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (α β γ : ConnChartIdx Q d) :
    (connPullbackTripleIso k Q I d α β γ).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (connTripleInr k Q I d α β γ).toRingHom) :=
  IsPullback.isoPullback_hom_snd _

@[reassoc] private theorem connPullbackTripleIso_hom_fst {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (α β γ : ConnChartIdx Q d) :
    (connPullbackTripleIso k Q I d α β γ).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ConnOverlapAlg k Q I d α β)
          (ConnTripleAlg k Q I d α β γ))) = pullback.fst _ _ := by
  rw [← connPullbackTripleIso_inv_fst, Iso.hom_inv_id_assoc]

/-- Gluing data `Scheme.GlueData.{u}` for the connected-graded point scheme `Γ_{A, d}`. -/
@[expose] noncomputable def connectedPointGlueData (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    Scheme.GlueData.{u} where
  J := ConnChartIdx Q d
  U α := Spec (.of (ConnChartAlg k Q I d α))
  V p := Spec (.of (ConnOverlapAlg k Q I d p.1 p.2))
  f α β := Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α)
    (ConnOverlapAlg k Q I d α β)))
  f_id α := by
    dsimp only [ConnOverlapAlg]; rw [connOverlapElem_self]
    have := localization_unit_isIso (.of (ConnChartAlg k Q I d α)); infer_instance
  t α β := Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom)
  t_id α := by
    change Spec.map (CommRingCat.ofHom (connTransitionHom k Q I d α α).toRingHom) = 𝟙 _
    rw [connTransitionHom_self]; exact Spec.map_id _
  t' α β γ := (connPullbackTripleIso k Q I d α β γ).hom ≫
    Spec.map (CommRingCat.ofHom (connTripleCycle k Q I d α β γ).toRingHom) ≫
      (connPullbackTripleIso k Q I d β γ α).inv
  t_fac α β γ := by
    rw [← connPullbackTripleIso_hom_fst]; simp only [Category.assoc]
    rw [connPullbackTripleIso_inv_snd, ← Spec.map_comp, ← Spec.map_comp]
    congr 2; ext a; exact DFunLike.congr_fun (connTripleCycle_comp_inr k Q α β γ) a
  cocycle α β γ := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    have hcid : CommRingCat.ofHom (connTripleCycle k Q I d γ α β).toRingHom ≫
        CommRingCat.ofHom (connTripleCycle k Q I d β γ α).toRingHom ≫
          CommRingCat.ofHom (connTripleCycle k Q I d α β γ).toRingHom = 𝟙 _ := by
      ext a; exact DFunLike.congr_fun (connTripleCycle_cycle k Q α β γ) a
    rw [← Category.assoc, hcid, Spec.map_id]; simp
  f_open _ _ := inferInstance

/-- The connected-graded point scheme `Γ_{A, d}` glued from `Spec (ConnChartAlg k Q I d α)`. -/
@[expose] noncomputable def connectedPointScheme (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    Scheme.{u} := (connectedPointGlueData k Q I d).glued

/-- Structure morphism `connectedPointScheme k Q I d ⟶ Spec (.of k)`. -/
noncomputable def connectedPointToSpec (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    connectedPointScheme k Q I d ⟶ Spec (.of k) :=
  Multicoequalizer.desc _ _
    (fun α ↦ Spec.map (CommRingCat.ofHom (algebraMap k (ConnChartAlg k Q I d α)))) fun p ↦ by
      obtain ⟨α, β⟩ := p; rw [GlueData.diagram_fst, GlueData.diagram_snd]
      change Spec.map (CommRingCat.ofHom (algebraMap _ (ConnOverlapAlg k Q I d α β))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (ConnChartAlg k Q I d α))) =
        (Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap _ (ConnOverlapAlg k Q I d β α)))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (ConnChartAlg k Q I d β)))
      rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; ext a; simp [← IsScalarTower.algebraMap_apply]

/-- The `α`-th open chart immersion `Spec (ConnChartAlg k Q I d α) ⟶ connectedPointScheme`. -/
noncomputable def connectedChartι (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α : ConnChartIdx Q d) : Spec (.of (ConnChartAlg k Q I d α)) ⟶ connectedPointScheme k Q I d :=
  (connectedPointGlueData k Q I d).ι α

instance instIsOpenImmersionConnectedChartι (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α : ConnChartIdx Q d) : IsOpenImmersion (connectedChartι k Q I d α) :=
  Scheme.GlueData.ι_isOpenImmersion (connectedPointGlueData k Q I d) α

@[reassoc (attr := simp)]
theorem connectedChartι_toSpec (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α : ConnChartIdx Q d) :
    connectedChartι k Q I d α ≫ connectedPointToSpec k Q I d =
      Spec.map (CommRingCat.ofHom (algebraMap k (ConnChartAlg k Q I d α))) :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The open chart immersions `connectedChartι k Q I d α` jointly cover `connectedPointScheme`. -/
theorem connectedChartι_jointly_surjective (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (z : connectedPointScheme k Q I d) :
    ∃ (α : ConnChartIdx Q d) (y : Spec (.of (ConnChartAlg k Q I d α))),
      connectedChartι k Q I d α y = z :=
  (connectedPointGlueData k Q I d).ι_jointly_surjective z

/-- Pullback square witnessing that `Spec (ConnOverlapAlg α β)` is the overlap of charts `α, β`. -/
theorem isPullback_connectedChartι (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β : ConnChartIdx Q d) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α)
        (ConnOverlapAlg k Q I d α β))))
      (Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d β)
          (ConnOverlapAlg k Q I d β α))))
      (connectedChartι k Q I d α) (connectedChartι k Q I d β) :=
  IsPullback.of_isLimit ((connectedPointGlueData k Q I d).vPullbackConeIsLimit α β)

/-- Gluing compatibility of `connectedChartι` along the transition isomorphism. -/
@[reassoc] theorem transition_connectedChartι (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (α β : ConnChartIdx Q d) :
    Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d β)
        (ConnOverlapAlg k Q I d β α))) ≫ connectedChartι k Q I d β =
      Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α)
        (ConnOverlapAlg k Q I d α β))) ≫ connectedChartι k Q I d α :=
  (connectedPointGlueData k Q I d).glue_condition α β

private theorem γSpecIso_inv_nat {R S : CommRingCat.{u}} (φ : R ⟶ S) (r : R) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (φ r) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) r).symm

private noncomputable def connChartSection {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α : ConnChartIdx Q d) : Spec (.of (ConnChartAlg k Q I d α)) ⟶ strongPointScheme k Q I d := by
  let A := ConnChartAlg k Q I d α
  let c : k →+* Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).inv.hom.comp (algebraMap k A)
  let u₀ : AuxArrowVar Q d → A := fun v ↦ Ideal.Quotient.mk (connChartIdeal k Q I d α)
    (MvPolynomial.X v)
  let w : AuxArrowVar Q d → Γ(Spec (.of A), ⊤) := fun v ↦ (Scheme.ΓSpecIso (.of A)).inv (u₀ v)
  have hJ : ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c w p = 0 := fun p hp ↦ by
    have h1 : MvPolynomial.eval₂Hom c w p =
        (Scheme.ΓSpecIso (.of A)).inv (MvPolynomial.aeval u₀ p) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have h0 : MvPolynomial.aeval u₀ p = 0 :=
      (connChartHomEquiv k Q (I := I) α A (AlgHom.id k A)).2.1 p hp
    rw [h1, h0, map_zero]
  have h1u : ∀ m : Fin d, IsUnit (u₀ (auxArrowVar m (α m))) := fun m ↦ by
    dsimp only [u₀]; rw [chartVar_self_eq_one]; exact isUnit_one
  have hin : IsIncomingUnimodular u₀ := fun m j ↦ by
    cases Subsingleton.elim j default
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨default, α m, rfl⟩) (h1u m)
  have hout : IsOutgoingUnimodular u₀ := fun m j ↦ by
    cases Subsingleton.elim j default
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨default, α m, rfl⟩) (h1u m)
  exact mkRelOpenHom k Q (multilinIdeal k Q d I) (inOpenOpens k Q d ⊓ outOpenOpens k Q d) c w hJ
    (Set.subset_inter
      ((range_subset_inOpenOpens_iff k Q c w).mpr
        ((isIncomingBasicOpenCover_spec_iff Q u₀).mpr hin))
      ((range_subset_outOpenOpens_iff k Q c w).mpr
        ((isOutgoingBasicOpenCover_spec_iff Q u₀).mpr hout)))

private theorem relOpenBase_connChartSection {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α : ConnChartIdx Q d) :
    relOpenBase k Q (connChartSection k Q (I := I) (d := d) α) =
      (Scheme.ΓSpecIso (.of (ConnChartAlg k Q I d α))).inv.hom.comp
        (algebraMap k (ConnChartAlg k Q I d α)) := relOpenBase_mkRelOpenHom ..

private theorem relOpenCoords_connChartSection {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α : ConnChartIdx Q d) (v : AuxArrowVar Q d) :
    relOpenCoords k Q (connChartSection k Q (I := I) (d := d) α) v =
      (Scheme.ΓSpecIso (.of (ConnChartAlg k Q I d α))).inv
        (Ideal.Quotient.mk (connChartIdeal k Q I d α) (MvPolynomial.X v)) :=
  congrFun (relOpenCoords_mkRelOpenHom ..) v

private theorem connChartSection_overlap_orbit {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    (α β : ConnChartIdx Q d) :
    ∃ g : (torusPresheaf (AuxiliaryQuiver Q d)).obj
        (op (Spec (.of (ConnOverlapAlg k Q I d α β)))),
      PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (strongPointScheme k Q I d)) (T := op _) g
        (Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α)
          (ConnOverlapAlg k Q I d α β))) ≫ connChartSection k Q (I := I) α) =
      (Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d β)
          (ConnOverlapAlg k Q I d β α)))) ≫ connChartSection k Q (I := I) β := by
  let R := ConnOverlapAlg k Q I d α β; let eR := (Scheme.ΓSpecIso (.of R)).inv
  let u₀ := connOverlapHomEquiv k Q (I := I) α β R (AlgHom.id k R)
  let w : Fin d → Γ(Spec (.of R), ⊤)ˣ := fun m ↦ Units.map eR.hom.toMonoidHom (u₀.2 m).unit⁻¹
  refine ⟨stepGauge Q w, relOpenHom_ext k Q ?_ ?_⟩
  · rw [relOpenBase_smul_strong, relOpenBase_comp, relOpenBase_comp, relOpenBase_connChartSection,
      relOpenBase_connChartSection]; ext r
    simp only [RingHom.comp_apply, CommRingCat.hom_comp, Scheme.Hom.comp_appTop]
    rw [γSpecIso_inv_nat, γSpecIso_inv_nat, γSpecIso_inv_nat]
    change eR (algebraMap (ConnChartAlg k Q I d α) R (algebraMap k _ r)) =
      eR ((connTransitionAlgEquiv k Q I d α β)
        (algebraMap (ConnChartAlg k Q I d β) _ (algebraMap k _ r)))
    simp [← IsScalarTower.algebraMap_apply]; rfl
  · rw [relOpenCoords_smul_strong]; funext v
    rw [torusScale_stepGauge, relOpenCoords_comp, relOpenCoords_comp, Function.comp_apply,
      Function.comp_apply, relOpenCoords_connChartSection, relOpenCoords_connChartSection]
    have hlhs : (Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α) R))).appTop
        ((Scheme.ΓSpecIso (.of (ConnChartAlg k Q I d α))).inv
          (Ideal.Quotient.mk (connChartIdeal k Q I d α) (MvPolynomial.X v))) = eR (u₀.1.1 v) :=
      γSpecIso_inv_nat (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α) R)) _
    have hrhs : (Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d β)
          (ConnOverlapAlg k Q I d β α)))).appTop
        ((Scheme.ΓSpecIso (.of (ConnChartAlg k Q I d β))).inv
          (Ideal.Quotient.mk (connChartIdeal k Q I d β) (MvPolynomial.X v))) =
        eR ((rescaleOverlapPoint k Q u₀).1.1 v) := by
      rw [← Spec.map_comp, γSpecIso_inv_nat]; congr 1
      have htr := congrFun (connOverlapHomEquiv_comp_transition k Q α β (AlgHom.id k R)) v
      rwa [AlgHom.id_comp] at htr
    rw [hlhs, hrhs, rescaleOverlapPoint_val, map_mul]; rfl

private theorem mem_basicOpen_finset_prod {T : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → Γ(T, ⊤)) (x : T) :
    x ∈ T.basicOpen (∏ i ∈ s, f i) ↔ ∀ i ∈ s, x ∈ T.basicOpen (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [T.basicOpen_of_isUnit isUnit_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Scheme.basicOpen_mul]; simp [ih]

private noncomputable def normOpen {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d) : T.Opens :=
  T.basicOpen (∏ i : Fin d, relOpenCoords k Q q (auxArrowVar i (α i)))

private theorem normOpen_isOpenCover {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) :
    TopologicalSpace.IsOpenCover (fun α : ConnChartIdx Q d ↦ normOpen k Q q α) := by
  rw [TopologicalSpace.IsOpenCover, eq_top_iff]; intro x _
  have hin : IsIncomingBasicOpenCover (relOpenCoords k Q q) :=
    (range_subset_inOpenOpens_iff k Q _ _).mp fun _ hy ↦ (range_relOpen_subset k Q q hy).1
  have hex : ∀ m : Fin d, ∃ a : ConnLoop Q,
      x ∈ T.basicOpen (relOpenCoords k Q q (auxArrowVar m a)) := fun m ↦ by
    obtain ⟨s, a, hx⟩ := hin m default x; cases Subsingleton.elim s default; exact ⟨a, hx⟩
  choose α hα using hex; rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨α, (mem_basicOpen_finset_prod _ _ _).mpr fun m _ ↦ hα m⟩

private noncomputable def normStepUnit {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d) (m : Fin d) :
    Γ((normOpen k Q q α : Scheme.{u}), ⊤)ˣ :=
  have hu : IsUnit (∏ i : Fin d,
      (normOpen k Q q α).ι.appTop (relOpenCoords k Q q (auxArrowVar i (α i)))) := by
    rw [← map_prod]; exact isUnit_basicOpen_self _
  ((isUnit_prod_fin_iff _).mp hu m).unit

private noncomputable def normChartRingHom {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d) :
    ConnChartAlg k Q I d α →+* Γ((normOpen k Q q α : Scheme.{u}), ⊤) := by
  let V : Scheme.{u} := (normOpen k Q q α : Scheme.{u}); let ιV : V ⟶ T := (normOpen k Q q α).ι
  let c : k →+* Γ(V, ⊤) := ιV.appTop.hom.comp (relOpenBase k Q q)
  let w : Fin d → Γ(V, ⊤)ˣ := fun m ↦ (normStepUnit k Q q α m)⁻¹
  let u : AuxArrowVar Q d → Γ(V, ⊤) := torusScale (stepGauge Q w) (ιV.appTop ∘ relOpenCoords k Q q)
  have hI : ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c u p = 0 :=
    eval₂Hom_torusScale_multilinIdeal_eq_zero k Q d c (stepGauge Q w) _ fun p hp ↦ by
      have h1 : MvPolynomial.eval₂Hom c (ιV.appTop ∘ relOpenCoords k Q q) p =
          ιV.appTop (MvPolynomial.eval₂Hom (relOpenBase k Q q) (relOpenCoords k Q q) p) := by
        change _ = ιV.appTop.hom _
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]; rfl
      rw [h1, relOpenCoords_annihilates k Q q p hp, map_zero]
  refine Ideal.Quotient.lift (connChartIdeal k Q I d α) (MvPolynomial.eval₂Hom c u)
    (eval₂Hom_connChartIdeal_eq_zero k Q α c u hI fun m ↦ by
      dsimp only [u]; rw [torusScale_stepGauge]; exact Units.mul_inv (normStepUnit k Q q α m))

private theorem normChartRingHom_mk_X {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d)
    (v : AuxArrowVar Q d) :
    normChartRingHom k Q q α (Ideal.Quotient.mk (connChartIdeal k Q I d α) (MvPolynomial.X v)) =
      (normOpen k Q q α).ι.appTop (relOpenCoords k Q q v) *
        ((normStepUnit k Q q α v.step)⁻¹).val := by
  change MvPolynomial.eval₂Hom _ (torusScale (stepGauge Q fun m ↦ (normStepUnit k Q q α m)⁻¹)
    ((normOpen k Q q α).ι.appTop ∘ relOpenCoords k Q q)) (MvPolynomial.X v) = _
  rw [MvPolynomial.eval₂Hom_X', torusScale_stepGauge]; rfl

private theorem normChartRingHom_algebraMap {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d) (r : k) :
    normChartRingHom k Q q α (algebraMap k (ConnChartAlg k Q I d α) r) =
      (normOpen k Q q α).ι.appTop (relOpenBase k Q q r) := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C r) = _; rw [MvPolynomial.eval₂Hom_C]; rfl

private theorem comp_normChartRingHom_eq {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d)
    {R : Type u} [CommRing R] (f : Γ((normOpen k Q q α : Scheme.{u}), ⊤) →+* R)
    (g : ConnChartAlg k Q I d α →+* R)
    (hbase : ∀ r : k, f ((normOpen k Q q α).ι.appTop (relOpenBase k Q q r)) =
      g (algebraMap k (ConnChartAlg k Q I d α) r))
    (hX : ∀ v : AuxArrowVar Q d,
      f ((normOpen k Q q α).ι.appTop (relOpenCoords k Q q v) *
        ((normStepUnit k Q q α v.step)⁻¹).val) =
      g (Ideal.Quotient.mk (connChartIdeal k Q I d α) (MvPolynomial.X v))) :
    f.comp (normChartRingHom k Q q α) = g := by
  apply Ideal.Quotient.ringHom_ext; apply MvPolynomial.ringHom_ext'
  · ext r; exact (congrArg f (normChartRingHom_algebraMap k Q q α r)).trans (hbase r)
  · intro v; exact (congrArg f (normChartRingHom_mk_X k Q q α v)).trans (hX v)

private noncomputable def toSpecMap {X : Scheme.{u}} {A : Type u} [CommRing A]
    (φ : A →+* Γ(X, ⊤)) : X ⟶ Spec (.of A) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

private theorem toSpecMap_appTop_ΓSpecIso_inv {X : Scheme.{u}} {A : Type u} [CommRing A]
    (φ : A →+* Γ(X, ⊤)) (a : A) :
    (toSpecMap φ).appTop ((Scheme.ΓSpecIso (.of A)).inv a) = φ a := by
  change (((Scheme.ΓSpecIso (.of A)).inv ≫
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop).hom) a = φ a
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]; simp

private theorem comp_toSpecMap {X Y : Scheme.{u}} {A : Type u} [CommRing A] (f : X ⟶ Y)
    (φ : A →+* Γ(Y, ⊤)) : f ≫ toSpecMap φ = toSpecMap (f.appTop.hom.comp φ) := by
  dsimp only [toSpecMap]
  rw [← Category.assoc, Scheme.toSpecΓ_naturality f, Category.assoc, ← Spec.map_comp]; rfl

private theorem toSpecMap_comp_SpecMap {X : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (φ : B →+* Γ(X, ⊤)) (ψ : A →+* B) :
    toSpecMap φ ≫ Spec.map (CommRingCat.ofHom ψ) = toSpecMap (φ.comp ψ) := by
  dsimp only [toSpecMap]; rw [Category.assoc, ← Spec.map_comp]; rfl

private theorem toSpecMap_appTop_eq {X : Scheme.{u}} {A : Type u} [CommRing A]
    (f : X ⟶ Spec (.of A)) :
    toSpecMap (f.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom) = f := by
  dsimp only [toSpecMap]
  have h : CommRingCat.ofHom (f.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom) =
      (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop := rfl
  rw [h, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality f, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private noncomputable def normChartHom {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d) :
    (normOpen k Q q α : Scheme.{u}) ⟶ Spec (.of (ConnChartAlg k Q I d α)) :=
  toSpecMap (normChartRingHom k Q q α)

private theorem normChartHom_orbit {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d) :
    PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
      (X := yoneda.obj (strongPointScheme k Q I d)) (T := op _)
      (stepGauge Q (fun m ↦ (normStepUnit k Q q α m)⁻¹)) ((normOpen k Q q α).ι ≫ q) =
    normChartHom k Q q α ≫ connChartSection k Q (I := I) α := by
  let V := normOpen k Q q α; refine relOpenHom_ext k Q ?_ ?_
  · rw [relOpenBase_smul_strong]
    change relOpenBase k Q (V.ι ≫ q) =
      relOpenBase k Q (normChartHom k Q q α ≫ connChartSection k Q α)
    rw [relOpenBase_comp, relOpenBase_comp, relOpenBase_connChartSection]
    ext r; simp only [RingHom.comp_apply]
    rw [normChartHom, toSpecMap_appTop_ΓSpecIso_inv, normChartRingHom_algebraMap]
  · rw [relOpenCoords_smul_strong]; funext v; rw [torusScale_stepGauge]
    change relOpenCoords k Q (V.ι ≫ q) v * ((normStepUnit k Q q α v.step)⁻¹).val =
      relOpenCoords k Q (normChartHom k Q q α ≫ connChartSection k Q α) v
    rw [relOpenCoords_comp, relOpenCoords_comp, Function.comp_apply, Function.comp_apply,
      relOpenCoords_connChartSection, normChartHom, toSpecMap_appTop_ΓSpecIso_inv,
      normChartRingHom_mk_X]

private theorem normChartHom_glue {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ}
    {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α β : ConnChartIdx Q d) :
    pullback.fst (normOpen k Q q α).ι (normOpen k Q q β).ι ≫
        normChartHom k Q q α ≫ connectedChartι k Q I d α =
      pullback.snd (normOpen k Q q α).ι (normOpen k Q q β).ι ≫
        normChartHom k Q q β ≫ connectedChartι k Q I d β := by
  let P : Scheme.{u} := pullback (normOpen k Q q α).ι (normOpen k Q q β).ι
  let p₁ : P ⟶ (normOpen k Q q α : Scheme.{u}) := pullback.fst _ _
  let p₂ : P ⟶ (normOpen k Q q β : Scheme.{u}) := pullback.snd _ _
  let φ₁ := p₁.appTop.hom.comp (normChartRingHom k Q q α)
  let φ₂ := p₂.appTop.hom.comp (normChartRingHom k Q q β)
  have hcondTop : ∀ r : Γ(T, ⊤),
      p₁.appTop ((normOpen k Q q α).ι.appTop r) = p₂.appTop ((normOpen k Q q β).ι.appTop r) :=
    fun r ↦ by
      have h := congrArg (fun f : P ⟶ T ↦ f.appTop r)
        (pullback.condition (f := (normOpen k Q q α).ι) (g := (normOpen k Q q β).ι))
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h
  have hφ₁X : ∀ w : AuxArrowVar Q d,
      φ₁ (Ideal.Quotient.mk (connChartIdeal k Q I d α) (MvPolynomial.X w)) =
        p₁.appTop ((normOpen k Q q α).ι.appTop (relOpenCoords k Q q w)) *
          p₁.appTop ((normStepUnit k Q q α w.step)⁻¹).val := fun w ↦ by
    change p₁.appTop (normChartRingHom k Q q α _) = _; rw [normChartRingHom_mk_X, map_mul]
  have huβ : IsUnit (φ₁ (connOverlapElem k Q I d α β)) := by
    rw [connOverlapElem, map_prod, isUnit_prod_fin_iff]; intro m; rw [hφ₁X, hcondTop]
    exact ((normStepUnit k Q q β m).isUnit.map p₂.appTop.hom).mul
      (((normStepUnit k Q q α m)⁻¹).isUnit.map p₁.appTop.hom)
  let ψ : ConnOverlapAlg k Q I d α β →+* Γ(P, ⊤) :=
    IsLocalization.Away.lift (connOverlapElem k Q I d α β) huβ
  have hψ₁x : ∀ x, ψ (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β) x) = φ₁ x :=
    IsLocalization.Away.lift_eq _ huβ
  have hψ₁ : ψ.comp (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β)) = φ₁ :=
    RingHom.ext hψ₁x
  have hψ₂ : (ψ.comp (connTransitionAlgEquiv k Q I d α β).toRingHom).comp
      (algebraMap (ConnChartAlg k Q I d β) (ConnOverlapAlg k Q I d β α)) = φ₂ := by
    let _ : Algebra k Γ(P, ⊤) := (p₁.appTop.hom.comp ((normOpen k Q q α).ι.appTop.hom.comp
      (relOpenBase k Q q))).toAlgebra
    have hφ₁k : ∀ r : k, φ₁ (algebraMap k (ConnChartAlg k Q I d α) r) = algebraMap k Γ(P, ⊤) r :=
      fun r ↦ congrArg p₁.appTop (normChartRingHom_algebraMap k Q q α r)
    have hφ₂k : ∀ r : k, φ₂ (algebraMap k (ConnChartAlg k Q I d β) r) = algebraMap k Γ(P, ⊤) r :=
      fun r ↦ (congrArg p₂.appTop (normChartRingHom_algebraMap k Q q β r)).trans
        (hcondTop (relOpenBase k Q q r)).symm
    let ψa : ConnOverlapAlg k Q I d α β →ₐ[k] Γ(P, ⊤) :=
      { toRingHom := ψ
        commutes' := fun r ↦ by
          change ψ (algebraMap k (ConnOverlapAlg k Q I d α β) r) = algebraMap k Γ(P, ⊤) r
          rw [IsScalarTower.algebraMap_apply k (ConnChartAlg k Q I d α), hψ₁x]; exact hφ₁k r }
    let φ₂a : ConnChartAlg k Q I d β →ₐ[k] Γ(P, ⊤) := { toRingHom := φ₂, commutes' := hφ₂k }
    have hAlgEq : (ψa.comp (connTransitionHom k Q I d α β)).comp
        (IsScalarTower.toAlgHom k (ConnChartAlg k Q I d β) (ConnOverlapAlg k Q I d β α)) = φ₂a := by
      apply (connChartHomEquiv k Q β Γ(P, ⊤)).injective; refine Subtype.ext <| funext fun v ↦ ?_
      have htr := congrFun (connOverlapHomEquiv_comp_transition k Q α β ψa) v
      change (connOverlapHomEquiv k Q β α Γ(P, ⊤) (ψa.comp (connTransitionHom k Q I d α β))).1.1 v =
        φ₂a (Ideal.Quotient.mk _ (MvPolynomial.X v))
      rw [htr, rescaleOverlapPoint_val]
      let uP := connOverlapHomEquiv k Q α β Γ(P, ⊤) ψa
      have huP : ∀ w : AuxArrowVar Q d, uP.1.1 w =
          p₁.appTop ((normOpen k Q q α).ι.appTop (relOpenCoords k Q q w)) *
            p₁.appTop ((normStepUnit k Q q α w.step)⁻¹).val := fun w ↦ (hψ₁x _).trans (hφ₁X w)
      have hφ₂v : φ₂a (Ideal.Quotient.mk _ (MvPolynomial.X v)) =
          p₂.appTop ((normOpen k Q q β).ι.appTop (relOpenCoords k Q q v)) *
            p₂.appTop ((normStepUnit k Q q β v.step)⁻¹).val := by
        change p₂.appTop (normChartRingHom k Q q β _) = _; rw [normChartRingHom_mk_X, map_mul]
      rw [huP v, hφ₂v, hcondTop (relOpenCoords k Q q v), mul_assoc]; congr 1
      apply ((normStepUnit k Q q β v.step).isUnit.map p₂.appTop.hom).mul_left_cancel
      have hr : p₂.appTop (normStepUnit k Q q β v.step).val *
          p₂.appTop ((normStepUnit k Q q β v.step)⁻¹).val = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hl : p₂.appTop (normStepUnit k Q q β v.step).val *
          (p₁.appTop ((normStepUnit k Q q α v.step)⁻¹).val * ((uP.2 v.step).unit⁻¹).val) = 1 := by
        have hstep : p₂.appTop (normStepUnit k Q q β v.step).val *
            p₁.appTop ((normStepUnit k Q q α v.step)⁻¹).val =
            uP.1.1 (auxArrowVar v.step (β v.step)) := by
          rw [huP]; congr 1
          exact (hcondTop (relOpenCoords k Q q (auxArrowVar v.step (β v.step)))).symm
        rw [← mul_assoc, hstep]; exact (uP.2 v.step).mul_val_inv
      exact hl.trans hr.symm
    exact congrArg AlgHom.toRingHom hAlgEq
  let z : P ⟶ Spec (.of (ConnOverlapAlg k Q I d α β)) := toSpecMap ψ
  have hz₁ : p₁ ≫ normChartHom k Q q α = z ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (ConnChartAlg k Q I d α) (ConnOverlapAlg k Q I d α β))) := by
    rw [normChartHom, comp_toSpecMap, toSpecMap_comp_SpecMap, hψ₁]
  have hz₂ : p₂ ≫ normChartHom k Q q β =
      z ≫ Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d β)
          (ConnOverlapAlg k Q I d β α))) := by
    rw [normChartHom, comp_toSpecMap, ← Category.assoc, toSpecMap_comp_SpecMap,
      toSpecMap_comp_SpecMap, hψ₂]
  rw [← Category.assoc, hz₁, Category.assoc, ← transition_connectedChartι k Q I d α β,
    ← Category.assoc (Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom)),
    ← Category.assoc z, ← hz₂, Category.assoc]

/-- Canonical `G`-invariant quotient morphism `strongPointScheme k Q I d ⟶ connectedPointScheme`. -/
noncomputable def strongPointToConnected (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    strongPointScheme k Q I d ⟶ connectedPointScheme k Q I d :=
  let U := strongPointScheme k Q I d
  (U.openCoverOfIsOpenCover _ (normOpen_isOpenCover k Q (𝟙 U))).glueMorphisms
    (fun α ↦ normChartHom k Q (𝟙 U) α ≫ connectedChartι k Q I d α)
    (fun α β ↦ normChartHom_glue k Q (𝟙 U) α β)

private theorem normChartHom_comp_strongPointToConnected {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} {T : Scheme.{u}} (q : T ⟶ strongPointScheme k Q I d) (α : ConnChartIdx Q d) :
    (normOpen k Q q α).ι ≫ q ≫ strongPointToConnected k Q I d =
      normChartHom k Q q α ≫ connectedChartι k Q I d α := by
  let U := strongPointScheme k Q I d
  have hqC : ∀ v, q.appTop (relOpenCoords k Q (𝟙 U) v) = relOpenCoords k Q q v := fun v ↦ by
    have hc := congrFun (relOpenCoords_comp k Q q (𝟙 U)) v; rw [Category.comp_id] at hc
    exact hc.symm
  have hpre : q ⁻¹ᵁ normOpen k Q (𝟙 U) α = normOpen k Q q α := by
    dsimp only [normOpen]; rw [Scheme.preimage_basicOpen_top, map_prod]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ hqC (auxArrowVar i (α i))
  let V := normOpen k Q q α; let W := normOpen k Q (𝟙 U) α
  let qRestr : (V : Scheme.{u}) ⟶ (W : Scheme.{u}) :=
    IsOpenImmersion.lift W.ι (V.ι ≫ q) (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
      have hx : x.1 ∈ q ⁻¹ᵁ W := by rw [hpre]; exact x.2
      exact hx)
  have hqRestr : qRestr ≫ W.ι = V.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
  have hqTop : ∀ r : Γ(U, ⊤), qRestr.appTop (W.ι.appTop r) = V.ι.appTop (q.appTop r) := fun r ↦ by
    have h := congrArg (fun f : (V : Scheme.{u}) ⟶ U ↦ f.appTop r) hqRestr
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h
  have hqNorm : qRestr ≫ normChartHom k Q (𝟙 U) α = normChartHom k Q q α := by
    rw [normChartHom, normChartHom, comp_toSpecMap]; congr 1
    refine comp_normChartRingHom_eq k Q (𝟙 U) α qRestr.appTop.hom (normChartRingHom k Q q α)
      (fun r ↦ ?_) (fun v ↦ ?_)
    · rw [hqTop, normChartRingHom_algebraMap]
      have hb := congrArg (fun f : k →+* Γ(T, ⊤) ↦ f r) (relOpenBase_comp k Q q (𝟙 U))
      rw [Category.comp_id] at hb; exact congrArg V.ι.appTop hb.symm
    · rw [map_mul, hqTop, hqC v, normChartRingHom_mk_X]; congr 1
      apply (normStepUnit k Q q α v.step).isUnit.mul_left_cancel
      have h1 : (normStepUnit k Q q α v.step).val =
          qRestr.appTop (normStepUnit k Q (𝟙 U) α v.step).val := by
        change V.ι.appTop (relOpenCoords k Q q (auxArrowVar v.step (α v.step))) =
          qRestr.appTop (W.ι.appTop (relOpenCoords k Q (𝟙 U) (auxArrowVar v.step (α v.step))))
        rw [hqTop, hqC]
      rw [h1, ← map_mul, Units.mul_inv, map_one, ← h1, Units.mul_inv]
  rw [← Category.assoc, ← hqRestr, Category.assoc]
  have hglue : W.ι ≫ strongPointToConnected k Q I d =
      normChartHom k Q (𝟙 U) α ≫ connectedChartι k Q I d α :=
    (U.openCoverOfIsOpenCover _ (normOpen_isOpenCover k Q (𝟙 U))).ι_glueMorphisms
      (fun γ ↦ normChartHom k Q (𝟙 U) γ ≫ connectedChartι k Q I d γ)
      (fun γ δ ↦ normChartHom_glue k Q (𝟙 U) γ δ) α
  rw [hglue, ← Category.assoc, hqNorm]

private theorem connChartSection_comp_strongPointToConnected {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (α : ConnChartIdx Q d) :
    connChartSection k Q (I := I) α ≫ strongPointToConnected k Q I d =
      connectedChartι k Q I d α := by
  let S := Spec (.of (ConnChartAlg k Q I d α)); let q := connChartSection k Q (I := I) (d := d) α
  have h1 : (∏ i : Fin d, relOpenCoords k Q q (auxArrowVar i (α i))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [relOpenCoords_connChartSection, chartVar_self_eq_one, map_one]
  let V := normOpen k Q q α
  have hVtop : V = ⊤ := by dsimp only [V, normOpen]; rw [h1]; exact S.basicOpen_of_isUnit isUnit_one
  have : IsIso V.ι := by rw [hVtop, ← Scheme.topIso_hom]; infer_instance
  rw [← cancel_epi V.ι, normChartHom_comp_strongPointToConnected k Q q α]
  suffices h : normChartHom k Q q α = V.ι by rw [h]
  have hring : normChartRingHom k Q q α = V.ι.appTop.hom.comp
      (Scheme.ΓSpecIso (.of (ConnChartAlg k Q I d α))).inv.hom := by
    rw [← RingHom.id_comp (normChartRingHom k Q q α)]
    refine comp_normChartRingHom_eq k Q q α (RingHom.id _) _ (fun r ↦ ?_) (fun v ↦ ?_)
    · simp only [RingHom.id_apply, RingHom.comp_apply]; rw [relOpenBase_connChartSection]; rfl
    · simp only [RingHom.id_apply, RingHom.comp_apply]
      have hm : (normStepUnit k Q q α v.step).val = 1 := by
        change V.ι.appTop (relOpenCoords k Q q (auxArrowVar v.step (α v.step))) = 1
        rw [relOpenCoords_connChartSection, chartVar_self_eq_one, map_one, map_one]
      have hinv : ((normStepUnit k Q q α v.step)⁻¹).val = 1 := by
        have h1' : (normStepUnit k Q q α v.step).val *
            ((normStepUnit k Q q α v.step)⁻¹).val = 1 := Units.mul_inv _
        rwa [hm, one_mul] at h1'
      rw [hinv, mul_one, relOpenCoords_connChartSection]
  rw [normChartHom, hring, toSpecMap_appTop_eq]

/-- The quotient morphism `strongPointToConnected` is invariant under the vertex-torus action. -/
theorem strongPointToConnected_smul (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    {T : Scheme.{u}} (g : (torusPresheaf (AuxiliaryQuiver Q d)).obj (op T))
    (q : T ⟶ strongPointScheme k Q I d) :
    PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
      (X := yoneda.obj (strongPointScheme k Q I d)) (T := op T) g q ≫
        strongPointToConnected k Q I d =
      q ≫ strongPointToConnected k Q I d := by
  let gf : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ := g
  let q' : T ⟶ strongPointScheme k Q I d := PresheafAction.smul
    (G := torusPresheaf (AuxiliaryQuiver Q d)) (X := yoneda.obj (strongPointScheme k Q I d))
    (T := op T) gf q
  have hqB : relOpenBase k Q q' = relOpenBase k Q q := relOpenBase_smul_strong k Q gf q
  have hqC : relOpenCoords k Q q' = torusScale gf (relOpenCoords k Q q) :=
    relOpenCoords_smul_strong k Q gf q
  refine (T.openCoverOfIsOpenCover _ (normOpen_isOpenCover k Q q)).hom_ext _ _ fun α₀ ↦ ?_
  let α : ConnChartIdx Q d := α₀
  have hVeq : normOpen k Q q' α = normOpen k Q q α := by
    ext x
    simp only [SetLike.mem_coe, normOpen, mem_basicOpen_finset_prod, Finset.mem_univ, forall_const]
    exact forall_congr' fun i ↦ by rw [congrFun hqC _, basicOpen_torusScale]
  let V := normOpen k Q q α; let V' := normOpen k Q q' α
  let eV : (V : Scheme.{u}) ≅ (V' : Scheme.{u}) := Scheme.isoOfEq T hVeq.symm
  have heV : eV.hom ≫ V'.ι = V.ι := Scheme.isoOfEq_hom_ι T hVeq.symm
  have heTop : ∀ z : Γ(T, ⊤), eV.hom.appTop (V'.ι.appTop z) = V.ι.appTop z := fun z ↦ by
    have h := congrArg (fun f : (V : Scheme.{u}) ⟶ T ↦ f.appTop z) heV
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h
  change V.ι ≫ q' ≫ strongPointToConnected k Q I d = V.ι ≫ q ≫ strongPointToConnected k Q I d
  rw [normChartHom_comp_strongPointToConnected k Q q α, ← heV, Category.assoc,
    normChartHom_comp_strongPointToConnected k Q q' α, ← Category.assoc]
  congr 1; rw [normChartHom, normChartHom, comp_toSpecMap]; congr 1
  refine comp_normChartRingHom_eq k Q q' α eV.hom.appTop.hom (normChartRingHom k Q q α)
    (fun r ↦ by rw [heTop, hqB, normChartRingHom_algebraMap]) (fun v ↦ ?_)
  rw [map_mul, normChartRingHom_mk_X]
  have hv1 : eV.hom.appTop (V'.ι.appTop (relOpenCoords k Q q' v)) =
      V.ι.appTop ((gf (auxVertex v.step.succ default)).val * relOpenCoords k Q q v *
        (gf (auxVertex v.step.castSucc default)).inv) := by
    rw [heTop, congrFun hqC v, torusScale_val,
      Subsingleton.elim v.tgt default, Subsingleton.elim v.src default]
  have hv2 : eV.hom.appTop (V'.ι.appTop (relOpenCoords k Q q' (auxArrowVar v.step (α v.step)))) =
      V.ι.appTop ((gf (auxVertex v.step.succ default)).val *
        relOpenCoords k Q q (auxArrowVar v.step (α v.step)) *
        (gf (auxVertex v.step.castSucc default)).inv) := by rw [heTop, congrFun hqC _]; rfl
  let c1 := Units.map V.ι.appTop.hom.toMonoidHom (gf (auxVertex v.step.succ default))
  let c0 := Units.map V.ι.appTop.hom.toMonoidHom (gf (auxVertex v.step.castSucc default))
  have hinv : eV.hom.appTop ((normStepUnit k Q q' α v.step)⁻¹).val =
      ((normStepUnit k Q q α v.step)⁻¹).val * c1.inv * c0.val := by
    apply (c1.isUnit.mul ((normStepUnit k Q q α v.step).isUnit.mul c0⁻¹.isUnit)).mul_left_cancel
    have hL : (c1.val * ((normStepUnit k Q q α v.step).val * c0.inv)) *
        eV.hom.appTop ((normStepUnit k Q q' α v.step)⁻¹).val = 1 := by
      have hEq : c1.val * ((normStepUnit k Q q α v.step).val * c0.inv) =
          eV.hom.appTop (normStepUnit k Q q' α v.step).val := by
        change V.ι.appTop (gf (auxVertex v.step.succ default)).val *
            (V.ι.appTop (relOpenCoords k Q q (auxArrowVar v.step (α v.step))) *
              V.ι.appTop (gf (auxVertex v.step.castSucc default)).inv) =
          eV.hom.appTop (V'.ι.appTop (relOpenCoords k Q q' (auxArrowVar v.step (α v.step))))
        rw [hv2, map_mul, map_mul, mul_assoc]
      rw [hEq, ← map_mul, Units.mul_inv, map_one]
    have hR : (c1.val * ((normStepUnit k Q q α v.step).val * c0.inv)) *
        (((normStepUnit k Q q α v.step)⁻¹).val * c1.inv * c0.val) = 1 := by
      calc (c1.val * ((normStepUnit k Q q α v.step).val * c0.inv)) *
            (((normStepUnit k Q q α v.step)⁻¹).val * c1.inv * c0.val)
          = (c1.val * c1.inv) * ((normStepUnit k Q q α v.step).val *
              ((normStepUnit k Q q α v.step)⁻¹).val) * (c0.inv * c0.val) := by ring
        _ = 1 := by rw [c1.val_inv, Units.mul_inv, c0.inv_val, mul_one, mul_one]
    exact hL.trans hR.symm
  rw [hv1, map_mul, map_mul, hinv]
  change (c1.val * V.ι.appTop (relOpenCoords k Q q v) * c0.inv) *
      (((normStepUnit k Q q α v.step)⁻¹).val * c1.inv * c0.val) = _
  calc (c1.val * V.ι.appTop (relOpenCoords k Q q v) * c0.inv) *
        (((normStepUnit k Q q α v.step)⁻¹).val * c1.inv * c0.val)
      = (V.ι.appTop (relOpenCoords k Q q v) * ((normStepUnit k Q q α v.step)⁻¹).val) *
          (c1.val * c1.inv) * (c0.inv * c0.val) := by ring
    _ = V.ι.appTop (relOpenCoords k Q q v) * ((normStepUnit k Q q α v.step)⁻¹).val := by
      rw [c1.val_inv, c0.inv_val, mul_one, mul_one]

/-- Quotient presheaf transformation
`quotientPresheaf G (yoneda.obj U_d(A)) ⟶ yoneda.obj Γ_{A,d}`. -/
noncomputable def connectedPointQuotientToScheme (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    quotientPresheaf (torusPresheaf (AuxiliaryQuiver Q d))
        (yoneda.obj (strongPointScheme k Q I d)) ⟶
      yoneda.obj (connectedPointScheme k Q I d) :=
  quotientPresheafDesc (yoneda.map (strongPointToConnected k Q I d)) fun T g f ↦ by
    rcases T with ⟨T₀⟩; exact strongPointToConnected_smul k Q I d g f

/-- **Categorical moduli property** of `(connectedPointScheme k Q I d,
connectedPointQuotientToScheme)`. -/
theorem isCategoricalModuli_connectedPointQuotientToScheme (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) :
    IsCategoricalModuli
      (quotientPresheaf (torusPresheaf (AuxiliaryQuiver Q d))
        (yoneda.obj (strongPointScheme k Q I d)))
      (connectedPointQuotientToScheme k Q I d) := by
  intro N ψ
  let s : ∀ α : ConnChartIdx Q d, Spec (.of (ConnChartAlg k Q I d α)) ⟶ N := fun α ↦
    ψ.app (op _) (Quotient.mk (PresheafAction.orbitSetoid _ _ _) (connChartSection k Q (I := I) α))
  let g : connectedPointScheme k Q I d ⟶ N :=
    Multicoequalizer.desc (connectedPointGlueData k Q I d).diagram N s fun p ↦ by
      obtain ⟨α, β⟩ := p; rw [GlueData.diagram_fst, GlueData.diagram_snd]
      let f1 := Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α)
        (ConnOverlapAlg k Q I d α β)))
      let f2 := Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d β)
          (ConnOverlapAlg k Q I d β α)))
      change f1 ≫ s α = f2 ≫ s β
      have hn1 := NatTrans.naturality_apply ψ f1.op
        (Quotient.mk (PresheafAction.orbitSetoid _ _ _) (connChartSection k Q (I := I) α))
      have hn2 := NatTrans.naturality_apply ψ f2.op
        (Quotient.mk (PresheafAction.orbitSetoid _ _ _) (connChartSection k Q (I := I) β))
      change ψ.app (op _) (Quotient.mk _ (f1 ≫ connChartSection k Q (I := I) α)) = f1 ≫ s α at hn1
      change ψ.app (op _) (Quotient.mk _ (f2 ≫ connChartSection k Q (I := I) β)) = f2 ≫ s β at hn2
      rw [← hn1, ← hn2]; congr 1
      obtain ⟨γ, hγ⟩ := connChartSection_overlap_orbit k Q (I := I) α β
      exact Quotient.sound ⟨γ⁻¹, by
        change PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
          (X := yoneda.obj (strongPointScheme k Q I d)) (T := op _) γ⁻¹
          (f2 ≫ connChartSection k Q (I := I) β) = f1 ≫ connChartSection k Q (I := I) α
        rw [← hγ, PresheafAction.inv_smul_smul]⟩
  have hgι : ∀ α, connectedChartι k Q I d α ≫ g = s α :=
    fun α ↦ Multicoequalizer.π_desc (connectedPointGlueData k Q I d).diagram N s _ α
  refine ⟨g, ?_, fun h hh ↦ ?_⟩
  · ext T c; rcases T with ⟨T₀⟩
    refine Quotient.inductionOn (s := PresheafAction.orbitSetoid _ _ (op T₀)) c fun q ↦ ?_
    change (q ≫ strongPointToConnected k Q I d) ≫ g = ψ.app (op T₀) (Quotient.mk _ q)
    refine (T₀.openCoverOfIsOpenCover _ (normOpen_isOpenCover k Q q)).hom_ext _ _ fun α₀ ↦ ?_
    let α : ConnChartIdx Q d := α₀; let V := normOpen k Q q α
    change V.ι ≫ (q ≫ strongPointToConnected k Q I d) ≫ g = V.ι ≫ ψ.app (op T₀) (Quotient.mk _ q)
    rw [← Category.assoc, normChartHom_comp_strongPointToConnected k Q q α, Category.assoc, hgι α]
    have hnV := NatTrans.naturality_apply ψ V.ι.op
      (Quotient.mk (PresheafAction.orbitSetoid _ _ (op T₀)) q)
    change ψ.app (op (V : Scheme.{u})) (Quotient.mk _ (V.ι ≫ q)) =
      V.ι ≫ ψ.app (op T₀) (Quotient.mk _ q) at hnV
    have hnN := NatTrans.naturality_apply ψ (normChartHom k Q q α).op
      (Quotient.mk (PresheafAction.orbitSetoid _ _ _) (connChartSection k Q (I := I) α))
    change ψ.app (op (V : Scheme.{u})) (Quotient.mk _ (normChartHom k Q q α ≫
        connChartSection k Q (I := I) α)) = normChartHom k Q q α ≫ s α at hnN
    rw [← hnV, ← hnN]; congr 1
    exact Quotient.sound ⟨stepGauge Q (fun m ↦ (normStepUnit k Q q α m)⁻¹),
      normChartHom_orbit k Q q α⟩
  · refine Multicoequalizer.hom_ext (connectedPointGlueData k Q I d).diagram _ _ fun α ↦ ?_
    change connectedChartι k Q I d α ≫ h = connectedChartι k Q I d α ≫ g
    rw [hgι α, ← connChartSection_comp_strongPointToConnected k Q (I := I) α, Category.assoc]
    exact congrArg (fun η ↦ η.app (op (Spec (.of (ConnChartAlg k Q I d α))))
      (Quotient.mk (PresheafAction.orbitSetoid _ _ _) (connChartSection k Q (I := I) α))) hh

/-- **Field-point bijectivity** of `connectedPointQuotientToScheme` at `Spec (.of Ω)` for every
field `Ω`. -/
theorem bijective_connectedPointQuotientToScheme_spec_field (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) (Ω : Type u) [Field Ω] :
    Function.Bijective ((connectedPointQuotientToScheme k Q I d).app (op (Spec (.of Ω)))) := by
  let S : Scheme.{u} := Spec (.of Ω)
  have huniq : Unique (Spec (.of Ω)) := inferInstanceAs (Unique (PrimeSpectrum Ω))
  have hlift : ∀ q : S ⟶ strongPointScheme k Q I d,
      ∃ (α : ConnChartIdx Q d) (h : S ⟶ Spec (.of (ConnChartAlg k Q I d α)))
        (g : (torusPresheaf (AuxiliaryQuiver Q d)).obj (op S)),
        PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
          (X := yoneda.obj (strongPointScheme k Q I d)) (T := op S) g q =
        h ≫ connChartSection k Q (I := I) α := fun q ↦ by
    have hin : IsIncomingBasicOpenCover (relOpenCoords k Q q) :=
      (range_subset_inOpenOpens_iff k Q _ _).mp fun _ hy ↦ (range_relOpen_subset k Q q hy).1
    have hex : ∀ m : Fin d, ∃ a : ConnLoop Q,
        (default : Spec (.of Ω)) ∈ S.basicOpen (relOpenCoords k Q q (auxArrowVar m a)) := fun m ↦ by
      obtain ⟨s, a, hx⟩ := hin m default default; cases Subsingleton.elim s default; exact ⟨a, hx⟩
    choose α hα using hex; let V := normOpen k Q q α
    have hVtop : V = ⊤ := top_unique fun x _ ↦ by
      rw [huniq.uniq x]; exact (mem_basicOpen_finset_prod _ _ _).mpr fun m _ ↦ hα m
    let eV : (V : Scheme.{u}) ≅ S := Scheme.isoOfEq S hVtop ≪≫ S.topIso
    have heV : eV.hom = V.ι := by
      dsimp only [eV]; rw [Iso.trans_hom, Scheme.topIso_hom, Scheme.isoOfEq_hom_ι]
    have hinvV : eV.inv ≫ V.ι = 𝟙 S := by rw [← heV, eV.inv_hom_id]
    let gV : (torusPresheaf (AuxiliaryQuiver Q d)).obj (op (V : Scheme.{u})) :=
      stepGauge Q (fun m ↦ (normStepUnit k Q q α m)⁻¹)
    refine ⟨α, eV.inv ≫ normChartHom k Q q α,
      ((torusPresheaf (AuxiliaryQuiver Q d)).map eV.inv.op).hom gV, ?_⟩
    have horb := congrArg (eV.inv ≫ ·) (normChartHom_orbit k Q q α)
    change (yoneda.obj (strongPointScheme k Q I d)).map eV.inv.op
        (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
          (X := yoneda.obj (strongPointScheme k Q I d)) (T := op (V : Scheme.{u})) gV (V.ι ≫ q)) =
      eV.inv ≫ normChartHom k Q q α ≫ connChartSection k Q (I := I) α at horb
    rw [PresheafAction.map_smul_apply] at horb
    change PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
      (X := yoneda.obj (strongPointScheme k Q I d)) (T := op S)
      (((torusPresheaf (AuxiliaryQuiver Q d)).map eV.inv.op).hom gV)
      (eV.inv ≫ V.ι ≫ q) = _ at horb
    rwa [← Category.assoc, hinvV, Category.id_comp, ← Category.assoc] at horb
  refine ⟨fun c₁ c₂ heq ↦ ?_, fun y ↦ ?_⟩
  · revert heq
    refine Quotient.inductionOn (s := PresheafAction.orbitSetoid _ _ (op S)) c₁ fun q₁ ↦ ?_
    refine Quotient.inductionOn (s := PresheafAction.orbitSetoid _ _ (op S)) c₂ fun q₂ heq ↦ ?_
    obtain ⟨α, h₁, g₁, hq₁⟩ := hlift q₁; obtain ⟨β, h₂, g₂, hq₂⟩ := hlift q₂
    have heq' : h₁ ≫ connectedChartι k Q I d α = h₂ ≫ connectedChartι k Q I d β := by
      rw [← connChartSection_comp_strongPointToConnected k Q (I := I) α,
        ← connChartSection_comp_strongPointToConnected k Q (I := I) β,
        ← Category.assoc, ← Category.assoc, ← hq₁, ← hq₂,
        strongPointToConnected_smul, strongPointToConnected_smul]; exact heq
    let pb := isPullback_connectedChartι k Q I d α β
    let z : S ⟶ Spec (.of (ConnOverlapAlg k Q I d α β)) := pb.lift h₁ h₂ heq'
    have hz₁ := pb.lift_fst h₁ h₂ heq'; have hz₂ := pb.lift_snd h₁ h₂ heq'
    obtain ⟨gOv, hgOv⟩ := connChartSection_overlap_orbit k Q (I := I) α β
    let g₃ := ((torusPresheaf (AuxiliaryQuiver Q d)).map z.op).hom gOv
    have hsm : PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (strongPointScheme k Q I d)) (T := op S) g₃
        (h₁ ≫ connChartSection k Q (I := I) α) = h₂ ≫ connChartSection k Q (I := I) β := by
      have hz := congrArg (z ≫ ·) hgOv
      change (yoneda.obj (strongPointScheme k Q I d)).map z.op
          (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
            (X := yoneda.obj (strongPointScheme k Q I d)) (T := op _) gOv _) = _ at hz
      rw [PresheafAction.map_smul_apply] at hz
      change PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
          (X := yoneda.obj (strongPointScheme k Q I d)) (T := op S) g₃
          (z ≫ Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d α)
            (ConnOverlapAlg k Q I d α β))) ≫ connChartSection k Q (I := I) α) =
        z ≫ (Spec.map (CommRingCat.ofHom (connTransitionAlgEquiv k Q I d α β).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (ConnChartAlg k Q I d β)
            (ConnOverlapAlg k Q I d β α)))) ≫ connChartSection k Q (I := I) β at hz
      rw [← Category.assoc, hz₁, ← Category.assoc, hz₂] at hz; exact hz
    refine Quotient.sound ⟨g₁⁻¹ * g₃⁻¹ * g₂, ?_⟩
    change PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
      (X := yoneda.obj (strongPointScheme k Q I d)) (T := op S) (g₁⁻¹ * g₃⁻¹ * g₂) q₂ = q₁
    rw [PresheafAction.mul_smul, PresheafAction.mul_smul, hq₂, ← hsm,
      PresheafAction.inv_smul_smul, ← hq₁, PresheafAction.inv_smul_smul]
  · let y0 : S ⟶ connectedPointScheme k Q I d := y
    obtain ⟨α, pt, hpt⟩ := connectedChartι_jointly_surjective k Q I d (y0 (default : Spec (.of Ω)))
    have hsub : Set.range y0 ⊆ Set.range (connectedChartι k Q I d α) := by
      rintro _ ⟨x, rfl⟩; rw [huniq.uniq x]; exact ⟨pt, hpt⟩
    let yα := IsOpenImmersion.lift (connectedChartι k Q I d α) y0 hsub
    refine ⟨Quotient.mk (PresheafAction.orbitSetoid _ _ (op S))
      (yα ≫ connChartSection k Q (I := I) α), ?_⟩
    change (yα ≫ connChartSection k Q (I := I) α) ≫ strongPointToConnected k Q I d = y0
    rw [Category.assoc, connChartSection_comp_strongPointToConnected, IsOpenImmersion.lift_fac]

/-- **Coarse moduli space theorem**: for connected-graded `kQ / I` (`[Unique Q]`),
`(connectedPointScheme k Q I d, connectedPointQuotientToScheme k Q I d)` is an
`isSpecAlgClosedField`-coarse moduli space for `quotientPresheaf G (yoneda.obj U_d(A))`. -/
theorem isCoarseModuli_connectedPointQuotientToScheme (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) :
    IsCoarseModuli isSpecAlgClosedField
      (quotientPresheaf (torusPresheaf (AuxiliaryQuiver Q d))
        (yoneda.obj (strongPointScheme k Q I d)))
      (connectedPointQuotientToScheme k Q I d) := by
  refine ⟨isCategoricalModuli_connectedPointQuotientToScheme k Q I d, fun X hX ↦ ?_⟩
  rcases hX with ⟨Ω, e⟩; let φ := connectedPointQuotientToScheme k Q I d
  let eSrc := (quotientPresheaf (torusPresheaf (AuxiliaryQuiver Q d))
    (yoneda.obj (strongPointScheme k Q I d))).mapIso e.op
  let eTgt := (yoneda.obj (connectedPointScheme k Q I d)).mapIso e.op
  have heSrc : Function.Bijective eSrc.hom := (isIso_iff_bijective eSrc.hom).mp inferInstance
  have heTgt : Function.Bijective eTgt.hom := (isIso_iff_bijective eTgt.hom).mp inferInstance
  have hcomp : Function.Bijective ((φ.app (op X) : _ → _) ∘ (eSrc.hom : _ → _)) := by
    have hcomm : eSrc.hom ≫ φ.app (op X) = φ.app (op (Spec (.of Ω))) ≫ eTgt.hom :=
      φ.naturality e.hom.op
    change Function.Bijective ((eSrc.hom ≫ φ.app (op X) : _ ⟶ _))
    rw [hcomm]; exact heTgt.comp (bijective_connectedPointQuotientToScheme_spec_field k Q I d Ω)
  exact (Function.Bijective.of_comp_iff _ heSrc).mp hcomp

end ConnectedModuli

/-! ### 3. `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

private theorem multilinIdeal_bot_eq_bot {k : Type*} [CommRing k] {Q : Type*} [Quiver Q]
    (d : ℕ) : multilinIdeal k Q d (⊥ : TwoSidedIdeal (pathAlgebra k Q)) = ⊥ := by
  rw [multilinIdeal_def, Ideal.span_eq_bot]; rintro _ ⟨_, _, f, hf, _, _, rfl⟩
  have hf0 : f = 0 := hf; rw [hf0, map_zero]

/-- Positive `[Nontrivial]` witness: `StrongPointLocus k TwoLoopQuiver ⊥ 1 k` is `Nontrivial`. -/
theorem nontrivial_strongPointLocus_twoLoop (k : Type w) [CommRing k] [Nontrivial k] :
    Nontrivial (StrongPointLocus k TwoLoopQuiver (⊥ : TwoSidedIdeal (pathAlgebra k TwoLoopQuiver))
      1 k) := by
  let arrowFin (v : AuxArrowVar TwoLoopQuiver 1) : Fin 2 := v.arrow
  have hmem : ∀ a : Fin 2,
      (fun v : AuxArrowVar TwoLoopQuiver 1 ↦ if arrowFin v = a then (1 : k) else 0)
        ∈ StrongPointLocus k TwoLoopQuiver ⊥ 1 k := fun a ↦ by
    refine ⟨⟨fun p hp ↦ by rw [multilinIdeal_bot_eq_bot] at hp; rw [hp, map_zero], fun m j ↦ ?_⟩,
      fun m j ↦ ?_⟩ <;>
    · cases j; exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨.vertex, a, rfl⟩)
        (by change IsUnit (if a = a then (1 : k) else 0); simp)
  refine ⟨⟨⟨_, hmem 0⟩, ⟨_, hmem 1⟩, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg Subtype.val h)
    (auxArrowVar (Q := TwoLoopQuiver) (0 : Fin 1) (s := .vertex) (t := .vertex) (0 : Fin 2))
  change (if (0 : Fin 2) = 0 then (1 : k) else 0) = (if (0 : Fin 2) = 1 then (1 : k) else 0) at h0
  simp at h0

private noncomputable def twoLoopUnitChartHom :
    ConnChartAlg ℚ TwoLoopQuiver ⊥ 1 (fun _ ↦ (0 : Fin 2)) →ₐ[ℚ] ℚ :=
  (connChartHomEquiv ℚ TwoLoopQuiver (fun _ ↦ (0 : Fin 2)) ℚ).symm
    ⟨fun _ ↦ 1, ⟨fun p hp ↦ by rw [multilinIdeal_bot_eq_bot] at hp; rw [hp, map_zero],
      fun _ ↦ rfl⟩⟩

/-- Positive `[Nontrivial]` witness: `connectedPointScheme ℚ TwoLoopQuiver ⊥ 1` is nonempty. -/
theorem nonempty_connectedPointScheme_twoLoop :
    Nonempty (connectedPointScheme ℚ TwoLoopQuiver ⊥ 1) :=
  ⟨(Spec.map (CommRingCat.ofHom twoLoopUnitChartHom.toRingHom) ≫
      connectedChartι ℚ TwoLoopQuiver ⊥ 1 (fun _ ↦ (0 : Fin 2))) (default : PrimeSpectrum ℚ)⟩

/-- Sharpness `[Nontrivial]` witness: on `CyclicMcKayQuiver 2 ![0, 1]`, `WeakPointLocus ≠
StrongPointLocus` (`[Subsingleton Q]` cannot be dropped from
`weakPointScheme_eq_strongPointScheme_of_subsingleton`). -/
theorem weakPointLocus_ne_strongPointLocus_witness (k : Type w) [CommRing k] [Nontrivial k] :
    let Q := CyclicMcKayQuiver 2 (![0, 1] : Fin 2 → ZMod 2)
    WeakPointLocus k Q (⊥ : TwoSidedIdeal (pathAlgebra k Q)) 2 k ≠
      StrongPointLocus k Q (⊥ : TwoSidedIdeal (pathAlgebra k Q)) 2 k := by
  intro Q hEq
  let u : AuxArrowVar Q 2 → k := fun v ↦ if v.step = 0 ∧ v.src = ⟨1⟩ then 0 else 1
  have hw : u ∈ WeakPointLocus k Q ⊥ 2 k := by
    refine ⟨fun p hp ↦ by rw [multilinIdeal_bot_eq_bot] at hp; rw [hp, map_zero], fun m j ↦ ?_⟩
    have h01 : (⟨0⟩ : Q) ≠ ⟨1⟩ := by decide
    rcases j with ⟨j⟩; fin_cases j
    · exact Ideal.eq_top_of_isUnit_mem _
        (Ideal.subset_span ⟨⟨0⟩, (⟨0, by decide⟩ : (⟨0⟩ : Q) ⟶ ⟨0⟩), rfl⟩)
        (by simp [u, h01])
    · exact Ideal.eq_top_of_isUnit_mem _
        (Ideal.subset_span ⟨⟨0⟩, (⟨1, by decide⟩ : (⟨0⟩ : Q) ⟶ ⟨1⟩), rfl⟩)
        (by simp [u, h01])
  have hs : u ∈ StrongPointLocus k Q ⊥ 2 k := hEq ▸ hw
  have hbot : Ideal.span {r : k | ∃ (t : Q) (a : (⟨1⟩ : Q) ⟶ t), r = u (auxArrowVar 0 a)} = ⊥ := by
    rw [Ideal.span_eq_bot]; rintro _ ⟨_, _, rfl⟩; simp [u]
  exact bot_ne_top (hbot.symm.trans (hs.2 0 ⟨1⟩))

/-- Sharpness `[Nontrivial]` witness: the unrigidified full torus action on
`strongPointScheme ℚ TwoLoopQuiver ⊥ 1` is not free (diagonal `-1` fixes every point). -/
theorem not_isFreeAction_fullTorus_strongPointScheme_twoLoop :
    ¬ IsFreeAction (torusPresheaf (AuxiliaryQuiver TwoLoopQuiver 1))
      (yoneda.obj (strongPointScheme ℚ TwoLoopQuiver ⊥ 1)) := by
  intro hfree
  let f : Spec (.of ℚ) ⟶ strongPointScheme ℚ TwoLoopQuiver ⊥ 1 :=
    Spec.map (CommRingCat.ofHom twoLoopUnitChartHom.toRingHom) ≫
      connChartSection ℚ TwoLoopQuiver (I := ⊥) (fun _ ↦ (0 : Fin 2))
  let g : (torusPresheaf (AuxiliaryQuiver TwoLoopQuiver 1)).obj (op (Spec (.of ℚ))) := fun _ ↦ -1
  have hfix : PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver TwoLoopQuiver 1))
      (X := yoneda.obj (strongPointScheme ℚ TwoLoopQuiver ⊥ 1)) (T := op (Spec (.of ℚ))) g f = f :=
    (stabilizer_strongPointScheme_eq_diagonal ℚ TwoLoopQuiver ⊥ 1 f g).mpr fun _ _ ↦ rfl
  have hneg : (-1 : Γ(Spec (.of ℚ), ⊤)) = 1 :=
    congrArg Units.val (congrFun (hfree (op (Spec (.of ℚ))) g f hfix) (auxVertex 0 .vertex))
  have hq : (-1 : ℚ) = 1 := by
    simpa only [map_neg, map_one] using congrArg (Scheme.ΓSpecIso (.of ℚ)).hom.hom hneg
  norm_num at hq

end Witnesses

end TauCeti.AlgebraicGeometry
