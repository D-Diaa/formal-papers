module

public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperMultilinear
public import PaperLib.AlgebraicGeometry.Positivity.AsymptoticCohomology
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Difference
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField

/-!
# Serre Vanishing, Top Self-Intersection Positivity, Cartier Restriction, and Serre's Criterion

Standard Lean axioms for Nakai–Moishezon and Kleiman's theorem:
1. `serre_vanishing_of_isVeryAmple` and `serre_vanishing_projective`: cohomology vanishing
   `H^q(X, F ⊗ H^{⊗ m}) = 0` (`q > 0`, `m ≫ 0`) for any ample `H` on a proper scheme over a
   Noetherian ring `R`.
2. `snapperIntersection_pos_of_isAmple`: strict positivity `0 < (H^d)` on an integral proper
   `k`-variety of dimension `d`.
3. `snapperIntersection_cons_isEffectiveCartier` and Noetherian dévissage helpers.
4. `isAmple_of_serre_vanishing`: Serre's cohomological ampleness criterion.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.LineBundleClass
  (FiniteCohomology finiteCohomology_mk cohomologyFinrank cohomologyFinrank_mk
    cohomologyFinrank_zero_mk_eq_finrank_globalSections)
open scoped Topology

namespace AlgebraicGeometry

section SerreVanishing

private lemma mk_twistingSheaf_nat (R : Type u) [CommRing R] (n m : ℕ) :
    LineBundleClass.mk
        (⟨Proj.twistingSheaf (ProperFiniteness.symGraded R n) (m : ℤ), inferInstance⟩ :
          InvertibleSheaf (ProperFiniteness.projSpace R n)) =
      (LineBundleClass.mk
        (⟨Proj.twistingSheaf (ProperFiniteness.symGraded R n) (1 : ℤ), inferInstance⟩ :
          InvertibleSheaf (ProperFiniteness.projSpace R n))) ^ m := by
  rw [← zpow_natCast]
  exact Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun j : ULift.{u} (Fin (n + 2)) ↦ ProperFiniteness.coord R n j.down)
    (fun j ↦ ProperFiniteness.coord_mem R n j.down)
    (Equiv.ulift.iSup_comp.trans (ProperFiniteness.iSup_chartOpen_eq_top R n)) (m : ℤ)

/-- **Serre vanishing for very ample invertible sheaves (under standard Lean axioms)** on a proper
scheme over a Noetherian ring `R`. -/
theorem serre_vanishing_of_isVeryAmple (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    {H : InvertibleSheaf X} (hH : H.IsVeryAmple R) (F : X.Modules) [F.IsCoherent] :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Scheme.Modules.Cohomology (F ⊗ (H.npow m).obj) q) := by
  obtain ⟨n, i₀, _, _, ⟨e₀⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mp hH
  let ιProj := (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).symm
  let π : (Fin (n + 2) → R) →ₗ[R] (Fin (n + 1) → R) :=
    LinearMap.funLeft R R Fin.castSucc
  have hπ : Function.Surjective π := fun w ↦
    ⟨fun i ↦ if h : i.1 < n + 1 then w ⟨i.1, h⟩ else 0, funext fun k ↦ by
      change (if h : k.1 < n + 1 then w ⟨k.1, h⟩ else 0) = w k
      simp [k.isLt]⟩
  let φ := _root_.SymmetricAlgebra.gradedMap R π
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := _root_.SymmetricAlgebra.map_surjective R π hπ x
    exact ⟨y, _root_.SymmetricAlgebra.gradedMap_apply R π y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let jProj : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) ⟶
      ProperFiniteness.projSpace R n :=
    Proj.map φ hφ_irrel
  have _ : IsClosedImmersion jProj := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  let i : X ⟶ ProperFiniteness.projSpace R n := i₀ ≫ ιProj.hom ≫ jProj
  have _ : IsClosedImmersion i := inferInstance
  let O1_sym :
      InvertibleSheaf
        (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) 1,
      inferInstance⟩
  let O1_proj : InvertibleSheaf (ProperFiniteness.projSpace R n) :=
    ⟨Proj.twistingSheaf (ProperFiniteness.symGraded R n) (1 : ℤ), inferInstance⟩
  have hj_pull :
      LineBundleClass.pullback jProj (LineBundleClass.mk O1_proj) =
        LineBundleClass.mk O1_sym := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨Proj.pullbackTwistingSheafIso φ hφ_irrel
      (_root_.SymmetricAlgebra.ι R (Fin (n + 2) → R))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (n + 2) → R))
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 2) → R) id (by simp)) 1⟩
  have hH_mk :
      LineBundleClass.mk H = LineBundleClass.pullback i (LineBundleClass.mk O1_proj) := by
    have h0 : LineBundleClass.mk H =
        LineBundleClass.pullback i₀ (LineBundleClass.mk (projectiveSpaceTwistingOne R n)) := by
      rw [LineBundleClass.pullback_mk]
      exact LineBundleClass.mk_eq_mk_iff.mpr ⟨e₀⟩
    have h1 : LineBundleClass.mk (projectiveSpaceTwistingOne R n) =
        LineBundleClass.pullback ιProj.hom (LineBundleClass.mk O1_sym) := by
      rw [projectiveSpaceTwistingOne_def, LineBundleClass.pullback_mk]
      rfl
    rw [h0, h1, ← hj_pull]
    simp only [i, LineBundleClass.pullback_comp]
  obtain ⟨m₀, hm₀⟩ := ProperFiniteness.serre_vanishing_of_closedImmersion_projSpace i F
  refine ⟨m₀, fun m hm q hq ↦ ?_⟩
  let Om_proj : InvertibleSheaf (ProperFiniteness.projSpace R n) :=
    ⟨Proj.twistingSheaf (ProperFiniteness.symGraded R n) (m : ℤ), inferInstance⟩
  have hm_mk :
      LineBundleClass.mk (H.npow m) =
        LineBundleClass.pullback i (LineBundleClass.mk Om_proj) := by
    rw [InvertibleSheaf.mk_npow, hH_mk, ← LineBundleClass.pullbackHom_apply, ← map_pow,
      LineBundleClass.pullbackHom_apply, ← mk_twistingSheaf_nat R n m]
  rw [LineBundleClass.pullback_mk] at hm_mk
  obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp hm_mk
  have eF : F ⊗ (H.npow m).obj ≅
      F ⊗ (Scheme.Modules.pullback i).obj
        (Proj.twistingSheaf (ProperFiniteness.symGraded R n) (m : ℤ)) :=
    whiskerLeftIso F em
  exact (ProperFiniteness.subsingleton_cohomology_iff_of_iso eF q).mpr (hm₀ m hm q hq)

/-- **Serre vanishing for arbitrary ample invertible sheaves (under standard Lean axioms)** on a
proper scheme over a Noetherian ring `R`. -/
theorem serre_vanishing_projective (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    {H : InvertibleSheaf X} (hH : H.IsAmple) (F : X.Modules) [F.IsCoherent] :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Scheme.Modules.Cohomology (F ⊗ (H.npow m).obj) q) := by
  have _ : IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of R))
  obtain ⟨r, hr, hV⟩ := hH.exists_forall_ge_npow_isVeryAmple R
  have hrpos : 0 < r := hr
  let Vr := H.npow r
  have hVr : Vr.IsVeryAmple R := hV r le_rfl
  have hvan_rem (j : Fin r) : ∃ mj : ℕ, ∀ t : ℕ, mj ≤ t → ∀ q : ℕ, 0 < q →
      Subsingleton (Scheme.Modules.Cohomology
        ((F ⊗ (H.npow j.1).obj) ⊗ (Vr.npow t).obj) q) := by
    have _ : (H.npow j.1).obj.IsFinitePresentation :=
      ((InvertibleSheaf.toFiniteLocallyFree X).obj (H.npow j.1)).property.2
    have _ : (F ⊗ (H.npow j.1).obj).IsCoherent := inferInstance
    exact serre_vanishing_of_isVeryAmple R hVr (F ⊗ (H.npow j.1).obj)
  choose mj hmj using hvan_rem
  let M : ℕ := Finset.univ.sup mj
  refine ⟨r * M, fun m hm q hq ↦ ?_⟩
  let j : Fin r := ⟨m % r, Nat.mod_lt m hrpos⟩
  have hdiv : M ≤ m / r := (Nat.le_div_iff_mul_le hrpos).mpr (by simpa [mul_comm] using hm)
  have hjM : mj j ≤ m / r := (Finset.le_sup (Finset.mem_univ j)).trans hdiv
  have hsub := hmj j (m / r) hjM q hq
  have hm_eq : r * (m / r) + j.1 = m := Nat.div_add_mod m r
  have hmk : LineBundleClass.mk (H.npow m) =
      LineBundleClass.mk ((H.npow j.1).tensorProduct (Vr.npow (m / r))) := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow]
    dsimp only [Vr]
    rw [InvertibleSheaf.mk_npow, ← pow_mul, ← pow_add, add_comm, hm_eq]
  obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  have eF : (F ⊗ (H.npow j.1).obj) ⊗ (Vr.npow (m / r)).obj ≅ F ⊗ (H.npow m).obj :=
    α_ F (H.npow j.1).obj (Vr.npow (m / r)).obj ≪≫
      whiskerLeftIso F
        ((InvertibleSheaf.tensorProductObjIso (H.npow j.1) (Vr.npow (m / r))).symm ≪≫ em.symm)
  exact (ProperFiniteness.subsingleton_cohomology_iff_of_iso eF q).mp hsub

end SerreVanishing

section AmplePositivity

private noncomputable def prodList {X : Scheme.{u}} (A : InvertibleSheaf X) (U : X.Opens)
    {ι : Type*} (g : ι → Γ(A.obj, U)) : (l : List ι) → Γ((A.npow l.length).obj, U)
  | [] => (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))
  | i :: t => InvertibleSheaf.tmulSection (A.npow t.length) A U (prodList A U g t) (g i)

private lemma map_prodList {X : Scheme.{u}} (A : InvertibleSheaf X) {U V : X.Opens} (j : V ⟶ U)
    {ι : Type*} (g : ι → Γ(A.obj, U)) (l : List ι) :
    (A.npow l.length).obj.presheaf.map j.op (prodList A U g l) =
      prodList A V (fun i ↦ A.obj.presheaf.map j.op (g i)) l := by
  induction l with
  | nil =>
    exact ((InvertibleSheaf.trivialObjIsoUnit X).inv.mapPresheaf.naturality_apply j.op
      (1 : Γ(X, U))).symm.trans (congrArg ((InvertibleSheaf.trivialObjIsoUnit X).inv.app V)
      (map_one (X.presheaf.map j.op).hom))
  | cons i t ih =>
    change (InvertibleSheaf.tensorProduct (A.npow t.length) A).obj.presheaf.map j.op
      (InvertibleSheaf.tmulSection (A.npow t.length) A U (prodList A U g t) (g i)) =
      InvertibleSheaf.tmulSection (A.npow t.length) A V
        (prodList A V (fun i ↦ A.obj.presheaf.map j.op (g i)) t)
        (A.obj.presheaf.map j.op (g i))
    rw [InvertibleSheaf.map_tmulSection, ih]

private lemma prodList_smul {X : Scheme.{u}} (A : InvertibleSheaf X) (U : X.Opens)
    {ι : Type*} (r : ι → Γ(X, U)) (e : Γ(A.obj, U)) (l : List ι) :
    prodList A U (fun i ↦ r i • e) l = (l.map r).prod • A.npowSection l.length U e := by
  induction l with
  | nil =>
    simp only [prodList, List.length_nil, List.map_nil, List.prod_nil,
      InvertibleSheaf.npowSection_zero]
    exact (one_smul _ _).symm
  | cons i t ih =>
    simp only [prodList, List.length_cons, List.map_cons, List.prod_cons,
      InvertibleSheaf.npowSection_succ]
    rw [ih, InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
      smul_smul, mul_comm]
    rfl

private lemma length_flatMap_replicate {d m : ℕ} (α : Fin (d + 1) →₀ ℕ)
    (hα : ∑ i : Fin (d + 1), α i = m) :
    ((List.finRange (d + 1)).flatMap (fun i ↦ List.replicate (α i) i)).length = m := by
  rw [List.length_flatMap]
  simpa [Fin.sum_univ_def] using hα

private lemma prod_map_flatMap_replicate {R : Type*} [CommMonoid R] {d : ℕ}
    (r : Fin (d + 1) → R) (α : Fin (d + 1) →₀ ℕ) :
    (((List.finRange (d + 1)).flatMap (fun i ↦ List.replicate (α i) i)).map r).prod =
      ∏ i : Fin (d + 1), r i ^ α i := by
  have hgen : ∀ l : List (Fin (d + 1)),
      ((l.flatMap (fun i ↦ List.replicate (α i) i)).map r).prod =
        (l.map (fun i ↦ r i ^ α i)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i t ih =>
      simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, ih]
  rw [hgen]
  simp [Fin.prod_univ_def]

private lemma snapperIntersection_zero_pos_of_isIntegral (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) :
    0 < snapperIntersection k 0 (fun _ ↦ H) := by
  have _ : IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : (𝟙_ X.Modules).IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr inferInstance
  rw [← snapperSheaf_unit_eq_snapperIntersection, snapperSheaf_def]
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S; simp [Finset.eq_empty_of_isEmpty]
  rw [huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty,
    ← LineBundleClass.mk_trivial, eulerCharTensorClass_mk]
  have e : (InvertibleSheaf.trivial X).obj ⊗ 𝟙_ X.Modules ≅ 𝟙_ X.Modules :=
    whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) _ ≪≫ λ_ _
  rw [Scheme.Modules.eulerCharBelow_congr k e 1, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_zero, zero_add, pow_zero, one_mul]
  have h1 : (1 : Γ(X, ⊤)) ≠ 0 := by
    intro h0
    have := congrArg (X.germToFunctionField ⊤) h0
    rw [map_one, map_zero] at this
    exact one_ne_zero this
  have _ : Nontrivial Γ((𝟙_ X.Modules : X.Modules), ⊤) := ⟨⟨(1 : Γ(X, ⊤)), 0, h1⟩⟩
  have e0 : Scheme.Modules.Cohomology (𝟙_ X.Modules) 0 ≃ₗ[k]
      Γ((𝟙_ X.Modules : X.Modules), ⊤) :=
    Scheme.Modules.cohomologyZeroBaseLinearEquiv k X _
  have _ : Nontrivial (Scheme.Modules.Cohomology (𝟙_ X.Modules) 0) :=
    e0.symm.injective.nontrivial
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (𝟙_ X.Modules) 0) :=
    finiteDimensional_cohomology_of_isProper k _ 0
  exact_mod_cast Module.finrank_pos (R := k) (M := Scheme.Modules.Cohomology (𝟙_ X.Modules) 0)

private lemma map_eqRec_prodList {X : Scheme.{u}} (A : InvertibleSheaf X) (U : X.Opens)
    {ι : Type*} (g : ι → Γ(A.obj, ⊤)) (l : List ι) {m : ℕ} (hl : l.length = m) :
    (A.npow m).obj.presheaf.map U.leTop.op
      (Eq.rec (motive := fun n _ ↦ Γ((A.npow n).obj, ⊤)) (prodList A ⊤ g l) hl) =
    Eq.rec (motive := fun n _ ↦ Γ((A.npow n).obj, U))
      (prodList A U (fun i ↦ A.obj.presheaf.map U.leTop.op (g i)) l) hl := by
  subst hl
  exact map_prodList A U.leTop g l

private lemma eqRec_smul_npowSection {X : Scheme.{u}} (A : InvertibleSheaf X) (U : X.Opens)
    {n m : ℕ} (h : n = m) (c : Γ(X, U)) (e : Γ(A.obj, U)) :
    Eq.rec (motive := fun k _ ↦ Γ((A.npow k).obj, U)) (c • A.npowSection n U e) h =
      c • A.npowSection m U e := by
  subst h; rfl

private lemma map_mulPowSection {X : Scheme.{u}} (L : InvertibleSheaf X) {M : InvertibleSheaf X}
    {m : ℕ} (d : ℕ) {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U))
    (w : Γ((InvertibleSheaf.tensorPowLeft L M m).obj, U)) :
    (InvertibleSheaf.tensorPowLeft L M (m + d)).obj.presheaf.map j.op
        (InvertibleSheaf.mulPowSection L d U s w) =
      InvertibleSheaf.mulPowSection L d V (L.obj.presheaf.map j.op s)
        ((InvertibleSheaf.tensorPowLeft L M m).obj.presheaf.map j.op w) := by
  induction d with
  | zero =>
    rw [InvertibleSheaf.mulPowSection_zero, InvertibleSheaf.mulPowSection_zero]
    rfl
  | succ d ih =>
    rw [InvertibleSheaf.mulPowSection_succ, InvertibleSheaf.mulPowSection_succ]
    change (InvertibleSheaf.tensorProduct L
        (InvertibleSheaf.tensorPowLeft L M (m + d))).obj.presheaf.map j.op
      (InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) U s
        (InvertibleSheaf.mulPowSection L d U s w)) =
      InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) V
        (L.obj.presheaf.map j.op s)
        (InvertibleSheaf.mulPowSection L d V (L.obj.presheaf.map j.op s)
          ((InvertibleSheaf.tensorPowLeft L M m).obj.presheaf.map j.op w))
    rw [InvertibleSheaf.map_tmulSection, ih]

private lemma mulPowSection_tensorPowLeftSection {X : Scheme.{u}} (L M : InvertibleSheaf X)
    (m d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    InvertibleSheaf.mulPowSection L d U s (InvertibleSheaf.tensorPowLeftSection L M m U s t) =
      InvertibleSheaf.tensorPowLeftSection L M (m + d) U s t := by
  induction d with
  | zero =>
    rw [InvertibleSheaf.mulPowSection_zero]
    rfl
  | succ d ih =>
    rw [InvertibleSheaf.mulPowSection_succ]
    change InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) U s
      (InvertibleSheaf.mulPowSection L d U s
        (InvertibleSheaf.tensorPowLeftSection L M m U s t)) =
      InvertibleSheaf.tensorPowLeftSection L M ((m + d) + 1) U s t
    rw [InvertibleSheaf.tensorPowLeftSection_succ, ih]

/-- **Strict positivity of top self-intersection of an ample line bundle** on an integral proper
`k`-variety of dimension `d`. -/
theorem snapperIntersection_pos_of_isAmple (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    {H : InvertibleSheaf X} (hH : H.IsAmple) :
    0 < snapperIntersection k (X.varietyDim k) (fun _ ↦ H) := by
  have _ : IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rcases Nat.eq_zero_or_pos (X.varietyDim k) with hd0 | hdpos
  · rw [hd0]; exact snapperIntersection_zero_pos_of_isIntegral k H
  · let d := X.varietyDim k
    let a := LineBundleClass.mk H
    let Id : ℝ := (snapperIntersection k d (fun _ ↦ H) : ℝ)
    have hdim_le : topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    have hchi := tendsto_factorial_mul_eulerCharThrough_npow_div k hdim_le H
    have hfin : ∀ m : ℕ, 0 < m → ∀ q ≤ d, FiniteCohomology k q (a ^ m) := by
      intro m _ q _
      rw [show a ^ m = LineBundleClass.mk (H.npow m) from (InvertibleSheaf.mk_npow H m).symm,
        finiteCohomology_mk]
      have _ : (H.npow m).obj.IsFinitePresentation :=
        ((InvertibleSheaf.toFiniteLocallyFree X).obj (H.npow m)).property.2
      have _ : (H.npow m).obj.IsCoherent :=
        (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr
          inferInstance
      exact finiteDimensional_cohomology_of_isProper k (H.npow m).obj q
    have hvan : ∀ q, 1 ≤ q → q ≤ d →
        Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (a ^ m) : ℝ) / (m : ℝ) ^ d)
          atTop (𝓝 0) := by
      intro q hq _
      have _ : (𝟙_ X.Modules).IsCoherent :=
        (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr
          inferInstance
      obtain ⟨m₀, hm₀⟩ := serre_vanishing_projective k hH (𝟙_ X.Modules)
      have hev : ∀ᶠ m : ℕ in atTop,
          (cohomologyFinrank k q (a ^ m) : ℝ) / (m : ℝ) ^ d = 0 := by
        refine (eventually_ge_atTop m₀).mono fun m hm ↦ ?_
        have hsub :
            Subsingleton (Scheme.Modules.Cohomology (𝟙_ X.Modules ⊗ (H.npow m).obj) q) :=
          hm₀ m hm q hq
        have hsub' : Subsingleton (Scheme.Modules.Cohomology (H.npow m).obj q) :=
          (ProperFiniteness.subsingleton_cohomology_iff_of_iso (λ_ (H.npow m).obj) q).mp hsub
        rw [show a ^ m = LineBundleClass.mk (H.npow m) from (InvertibleSheaf.mk_npow H m).symm,
          cohomologyFinrank_mk, Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
    obtain ⟨htend0, -, -, -, -⟩ :=
      LineBundleClass.asymptoticRiemannRoch_of_higher_tendsto_zero hdpos hfin hchi hvan
    obtain ⟨trSet, htr⟩ := exists_isTranscendenceBasis k X.functionField
    have hcard : Cardinal.mk trSet = (d : Cardinal.{u}) := by
      rw [htr.cardinalMk_eq_trdeg, Scheme.cast_varietyDim_eq_trdeg_functionField k]
    have hcard' : Cardinal.mk trSet = Cardinal.mk (ULift.{u} (Fin d)) := by
      rw [hcard, Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
    obtain ⟨eBij⟩ := Cardinal.eq.mp hcard'
    let f : Fin d → X.functionField := fun i ↦ (eBij.symm (ULift.up i)).1
    have hf_ind : AlgebraicIndependent k f :=
      htr.1.comp (fun i ↦ eBij.symm (ULift.up i)) (eBij.symm.injective.comp ULift.up_injective)
    let η := genericPoint X
    obtain ⟨r, hr, hLr⟩ := (InvertibleSheaf.isAmple_iff.mp hH).exists_pos_forall_mk_eq η
    obtain ⟨s, hηs, hUaff⟩ := hLr (H.npow r) (InvertibleSheaf.mk_npow H r)
    let U : X.Opens := (H.npow r).obj.nonvanishingLocus s
    have hU : IsAffineOpen U := hUaff
    have hηU : η ∈ U := hηs
    have _ : Nonempty U := ⟨⟨η, hηU⟩⟩
    have _ := functionField_isFractionRing_of_isAffineOpen X U hU
    have hfrac (i : Fin d) := IsFractionRing.div_surjective (A := Γ(X, U)) (f i)
    choose num den hden hdiv using hfrac
    let b₀ : Γ(X, U) := ∏ i : Fin d, den i
    have hb₀_ne : X.germToFunctionField U b₀ ≠ 0 := by
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden i)
    let c' : Fin d → Γ(X, U) := fun i ↦ num i * ∏ j ∈ Finset.univ.erase i, den j
    let rVec : Fin (d + 1) → Γ(X, U) := Fin.cons b₀ c'
    have hrVec_eq (i : Fin d) :
        X.germToFunctionField U (rVec i.succ) = X.germToFunctionField U b₀ * f i := by
      change X.germToFunctionField U (num i * ∏ j ∈ Finset.univ.erase i, den j) = _
      have hmul_b : b₀ = den i * ∏ j ∈ Finset.univ.erase i, den j :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      have hfd : X.germToFunctionField U (den i) * f i = X.germToFunctionField U (num i) := by
        have hd0 : X.germToFunctionField U (den i) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden i)
        have hd_div := hdiv i
        rw [RingHom.algebraMap_toAlgebra] at hd_div
        rw [← hd_div, mul_div_cancel₀ _ hd0]
      rw [map_mul, hmul_b, map_mul]
      linear_combination (X.germToFunctionField U (∏ j ∈ Finset.univ.erase i, den j)) * hfd.symm
    let M₁ := InvertibleSheaf.trivial X
    let L₁ := H.npow r
    let t1 : Γ(M₁.obj, U) := (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))
    have ht1_nv : M₁.obj.nonvanishingLocus t1 = U := by
      simpa [t1] using (Scheme.Modules.nonvanishingLocus_hom_app
        (InvertibleSheaf.trivialObjIsoUnit X).symm (1 : Γ(X, U))).trans
        ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, U))).trans X.basicOpen_one)
    have hgl (j : Fin (d + 1)) : ∃ (k₀ : ℕ) (_ : 1 ≤ k₀)
        (u : Γ((InvertibleSheaf.tensorPowLeft L₁ M₁ k₀).obj, ⊤)),
        (InvertibleSheaf.tensorPowLeft L₁ M₁ k₀).obj.presheaf.map U.leTop.op u =
          InvertibleSheaf.tensorPowLeftSection L₁ M₁ k₀ U (L₁.obj.presheaf.map U.leTop.op s)
            (rVec j • t1) ∧
        (InvertibleSheaf.tensorPowLeft L₁ M₁ k₀).obj.nonvanishingLocus u =
          M₁.obj.nonvanishingLocus (rVec j • t1) :=
      InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq L₁ M₁ s (rVec j • t1)
    choose kVec _ uVec huVec_res _ using hgl
    let K : ℕ := max 1 (Finset.univ.sup kVec)
    have hK_pos : 1 ≤ K := le_max_left _ _
    have hk_le (j : Fin (d + 1)) : kVec j ≤ K :=
      (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
    let pad (j : Fin (d + 1)) :
        Γ((InvertibleSheaf.tensorPowLeft L₁ M₁ K).obj, ⊤) :=
      Eq.rec (motive := fun n _ ↦ Γ((InvertibleSheaf.tensorPowLeft L₁ M₁ n).obj, ⊤))
        (InvertibleSheaf.mulPowSection L₁ (K - kVec j) ⊤ s (uVec j))
        (Nat.add_sub_of_le (hk_le j))
    have hpad_res (j : Fin (d + 1)) :
        (InvertibleSheaf.tensorPowLeft L₁ M₁ K).obj.presheaf.map U.leTop.op (pad j) =
          rVec j • InvertibleSheaf.tensorPowLeftSection L₁ M₁ K U
            (L₁.obj.presheaf.map U.leTop.op s) t1 := by
      have hrec : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
          (x : Γ((InvertibleSheaf.tensorPowLeft L₁ M₁ n₁).obj, ⊤)),
          (InvertibleSheaf.tensorPowLeft L₁ M₁ n₂).obj.presheaf.map U.leTop.op
            (Eq.rec (motive := fun n _ ↦
              Γ((InvertibleSheaf.tensorPowLeft L₁ M₁ n).obj, ⊤)) x h) =
          Eq.rec (motive := fun n _ ↦ Γ((InvertibleSheaf.tensorPowLeft L₁ M₁ n).obj, U))
            ((InvertibleSheaf.tensorPowLeft L₁ M₁ n₁).obj.presheaf.map U.leTop.op x) h := by
        intro n₁ n₂ h x; subst h; rfl
      dsimp only [pad]
      rw [hrec, map_mulPowSection, huVec_res j, mulPowSection_tensorPowLeftSection]
      have hcomm_smul : ∀ (a : ℕ) (h : a = K),
          Eq.rec (motive := fun n _ ↦ Γ((InvertibleSheaf.tensorPowLeft L₁ M₁ n).obj, U))
            (InvertibleSheaf.tensorPowLeftSection L₁ M₁ a U
              (L₁.obj.presheaf.map U.leTop.op s) (rVec j • t1)) h =
            rVec j • InvertibleSheaf.tensorPowLeftSection L₁ M₁ K U
              (L₁.obj.presheaf.map U.leTop.op s) t1 := by
        intro n h; subst h
        exact InvertibleSheaf.tensorPowLeftSection_smul_right L₁ M₁ K U (rVec j) _ t1
      exact hcomm_smul _ _
    let N : ℕ := r * K
    have hN_pos : 1 ≤ N := Nat.mul_pos hr hK_pos
    have hmk_K : LineBundleClass.mk (InvertibleSheaf.tensorPowLeft L₁ M₁ K) =
        LineBundleClass.mk (H.npow N) := by
      rw [InvertibleSheaf.mk_tensorPowLeft, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow]
      dsimp only [L₁, M₁, N]
      rw [LineBundleClass.mk_trivial, mul_one, ← pow_mul]
    obtain ⟨eK⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_K
    let AN : InvertibleSheaf X := H.npow N
    let g : Fin (d + 1) → Γ(AN.obj, ⊤) := fun j ↦ eK.hom.app ⊤ (pad j)
    let e₀ : Γ(AN.obj, U) := eK.hom.app U
      (InvertibleSheaf.tensorPowLeftSection L₁ M₁ K U (L₁.obj.presheaf.map U.leTop.op s) t1)
    have he₀_nv : AN.obj.nonvanishingLocus e₀ = U := by
      rw [Scheme.Modules.nonvanishingLocus_hom_app,
        InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos L₁ M₁ hK_pos,
        Scheme.Modules.nonvanishingLocus_map, ht1_nv]
      change (U ⊓ U) ⊓ U = U
      rw [inf_idem, inf_idem]
    have hg_res (j : Fin (d + 1)) :
        AN.obj.presheaf.map U.leTop.op (g j) = rVec j • e₀ := by
      dsimp only [g, e₀, AN]
      have hnat := eK.hom.mapPresheaf.naturality_apply U.leTop.op (pad j)
      change eK.hom.app U ((InvertibleSheaf.tensorPowLeft L₁ M₁ K).obj.presheaf.map U.leTop.op
        (pad j)) = (H.npow N).obj.presheaf.map U.leTop.op (eK.hom.app ⊤ (pad j)) at hnat
      rw [← hnat, hpad_res j, Scheme.Modules.Hom.app_smul]
    have hlower (m : ℕ) : (Nat.choose (m + d) d : ℝ) ≤
        (cohomologyFinrank k 0 (a ^ (N * m)) : ℝ) := by
      let S_m : Finset (Fin (d + 1) →₀ ℕ) :=
        (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag m
      have hcard_S : S_m.card = Nat.choose (m + d) d := by
        rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
          Nat.multichoose_eq, show d + 1 + m - 1 = m + d by omega, Nat.choose_symm_add]
      let sec (α : S_m) : Γ((AN.npow m).obj, ⊤) :=
        let l := (List.finRange (d + 1)).flatMap (fun i ↦ List.replicate (α.1 i) i)
        Eq.rec (motive := fun n _ ↦ Γ((AN.npow n).obj, ⊤)) (prodList AN ⊤ g l)
          (length_flatMap_replicate α.1 (Finset.mem_finsuppAntidiag.mp α.2).1)
      have hli : LinearIndependent k sec := by
        rw [Fintype.linearIndependent_iff]
        intro c hc α
        have hcU := congrArg ((AN.npow m).obj.presheaf.map U.leTop.op) hc
        rw [map_zero, map_sum] at hcU
        have hterm (β : S_m) : (AN.npow m).obj.presheaf.map U.leTop.op (c β • sec β) =
            (X.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections k X (c β)) *
              ∏ i : Fin (d + 1), rVec i ^ β.1 i) • AN.npowSection m U e₀ := by
          rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.map_smul]
          have hsec_res : (AN.npow m).obj.presheaf.map U.leTop.op (sec β) =
              (∏ i : Fin (d + 1), rVec i ^ β.1 i) • AN.npowSection m U e₀ := by
            dsimp only [sec]
            rw [map_eqRec_prodList]
            have hfn :
                (fun i ↦ AN.obj.presheaf.map U.leTop.op (g i)) = (fun i ↦ rVec i • e₀) :=
              funext hg_res
            rw [hfn, prodList_smul, prod_map_flatMap_replicate, eqRec_smul_npowSection]
          rw [hsec_res, smul_smul]
        simp_rw [hterm] at hcU
        rw [← Finset.sum_smul] at hcU
        have hU_nv : U ≤ (AN.npow m).obj.nonvanishingLocus (AN.npowSection m U e₀) := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · subst hm0; rw [InvertibleSheaf.nonvanishingLocus_npowSection_zero]
          · rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos AN hmpos U e₀, he₀_nv]
        have hsumU : ∑ β : S_m,
            X.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections k X (c β)) *
              ∏ i : Fin (d + 1), rVec i ^ β.1 i = 0 :=
          Scheme.Modules.injective_smul_of_le_nonvanishingLocus hU_nv
            (hcU.trans (zero_smul Γ(X, U) _).symm)
        have hsumK := congrArg (X.germToFunctionField U) hsumU
        rw [map_zero, map_sum] at hsumK
        let x₀ : X.functionField := X.germToFunctionField U b₀
        have htermK (β : S_m) : X.germToFunctionField U
            (X.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections k X (c β)) *
              ∏ i : Fin (d + 1), rVec i ^ β.1 i) =
            x₀ ^ m * (algebraMap k X.functionField (c β) *
              ∏ i : Fin d, f i ^ β.1 i.succ) := by
          rw [map_mul, map_prod]
          have hbase : X.germToFunctionField U
              (X.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections k X (c β))) =
              algebraMap k X.functionField (c β) := by
            rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
              Scheme.baseRingToFunctionField_apply]
            exact TopCat.Presheaf.germ_res_apply X.presheaf U.leTop (genericPoint X) hηU _
          rw [hbase, Fin.prod_univ_succ]
          have hr0 : X.germToFunctionField U (rVec 0) = x₀ := rfl
          have hrsucc : ∀ i : Fin d,
              (X.germToFunctionField U (rVec i.succ)) ^ β.1 i.succ =
                x₀ ^ β.1 i.succ * f i ^ β.1 i.succ := fun i ↦ by
            rw [hrVec_eq i, mul_pow]
          simp_rw [map_pow, hr0, hrsucc, Finset.prod_mul_distrib]
          have hdeg : β.1 0 + ∑ i : Fin d, β.1 i.succ = m := by
            simpa [Fin.sum_univ_succ] using (Finset.mem_finsuppAntidiag.mp β.2).1
          rw [Finset.prod_pow_eq_pow_sum, ← mul_assoc (x₀ ^ β.1 0), ← pow_add, hdeg]
          ring
        simp_rw [htermK, ← Finset.mul_sum] at hsumK
        have hxm_ne : x₀ ^ m ≠ 0 := pow_ne_zero m hb₀_ne
        have hpolyK : ∑ β : S_m, algebraMap k X.functionField (c β) *
            ∏ i : Fin d, f i ^ β.1 i.succ = 0 :=
          (mul_eq_zero.mp hsumK).resolve_left hxm_ne
        let tail (β : S_m) : Fin d →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun i ↦ β.1 i.succ)
        have htail_inj : Function.Injective tail := by
          intro β γ hbg
          have hsucc : ∀ i : Fin d, β.1 i.succ = γ.1 i.succ := fun i ↦
            congrFun (Finsupp.equivFunOnFinite.symm.injective hbg) i
          have hb_sum : β.1 0 + ∑ i : Fin d, β.1 i.succ = m := by
            simpa [Fin.sum_univ_succ] using (Finset.mem_finsuppAntidiag.mp β.2).1
          have hg_sum : γ.1 0 + ∑ i : Fin d, γ.1 i.succ = m := by
            simpa [Fin.sum_univ_succ] using (Finset.mem_finsuppAntidiag.mp γ.2).1
          have h0 : β.1 0 = γ.1 0 := by
            have hs_eq : ∑ i : Fin d, β.1 i.succ = ∑ i : Fin d, γ.1 i.succ :=
              Finset.sum_congr rfl fun i _ ↦ hsucc i
            omega
          ext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · exact h0
          · exact hsucc i
        let p : MvPolynomial (Fin d) k :=
          ∑ β : S_m, MvPolynomial.C (c β) * MvPolynomial.monomial (tail β) 1
        have haeval : MvPolynomial.aeval f p = 0 := by
          simp only [p, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_monomial,
            map_one, one_mul, Finsupp.prod]
          refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans hpolyK
          congr 1
          have hsupp : (tail β).support ⊆ Finset.univ := Finset.subset_univ _
          rw [Finset.prod_subset hsupp fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero]]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          change f i ^ (Finsupp.equivFunOnFinite.symm (fun j ↦ β.1 j.succ)) i = _
          simp
        have hp0 : p = 0 := hf_ind (haeval.trans (map_zero _).symm)
        have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (tail α)) hp0
        rw [map_zero] at hcoeff
        simp only [MvPolynomial.coeffAddMonoidHom_apply, p, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial] at hcoeff
        have hsingle : (∑ β : S_m, c β * if tail β = tail α then (1 : k) else 0) = c α := by
          rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hne
            have : tail β ≠ tail α := fun h ↦ hne (htail_inj h)
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ α) hmem
        exact hsingle.symm.trans hcoeff
      have _ : (AN.npow m).obj.IsFinitePresentation :=
        ((InvertibleSheaf.toFiniteLocallyFree X).obj (AN.npow m)).property.2
      have _ : (AN.npow m).obj.IsCoherent :=
        (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr
          inferInstance
      have _ : FiniteDimensional k (Scheme.Modules.Cohomology (AN.npow m).obj 0) :=
        finiteDimensional_cohomology_of_isProper k (AN.npow m).obj 0
      have _ : Module.Finite k Γ((AN.npow m).obj, ⊤) :=
        Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X (AN.npow m).obj)
      have hfin_rank : S_m.card ≤ Module.finrank k Γ((AN.npow m).obj, ⊤) :=
        by simpa using hli.fintype_card_le_finrank
      have hpow_mk : a ^ (N * m) = LineBundleClass.mk (AN.npow m) := by
        rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul]
      rw [hpow_mk, cohomologyFinrank_zero_mk_eq_finrank_globalSections, ← hcard_S]
      exact_mod_cast hfin_rank
    have hN_tend : Tendsto (fun m : ℕ ↦ N * m) atTop atTop := tendsto_atTop_atTop.mpr
      fun b ↦ ⟨b, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_left m hN_pos)⟩
    have htend_sub := htend0.comp hN_tend
    have hbound : ∀ᶠ m : ℕ in atTop,
        (1 : ℝ) / (N : ℝ) ^ d ≤
          (d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ (N * m)) : ℝ) /
            (((N * m : ℕ) : ℝ) ^ d) := by
      refine (eventually_ge_atTop 1).mono fun m hm ↦ ?_
      have hmd : m ^ d ≤ d.factorial * Nat.choose (m + d) d := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        have hpow_eq : m ^ d = ∏ _i ∈ Finset.range d, m := by simp
        rw [hpow_eq]
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have hid : i < d := Finset.mem_range.mp hi
        omega
      have hmdR : (m : ℝ) ^ d ≤ (d.factorial : ℝ) * (Nat.choose (m + d) d : ℝ) := by
        exact_mod_cast hmd
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
      have hN_posR : (0 : ℝ) < (N : ℝ) ^ d := by positivity
      have hNm_eq : (((N * m : ℕ) : ℝ) ^ d) = (N : ℝ) ^ d * (m : ℝ) ^ d := by
        rw [Nat.cast_mul, mul_pow]
      rw [hNm_eq, div_le_div_iff₀ hN_posR (mul_pos hN_posR hm_pos)]
      calc
        1 * ((N : ℝ) ^ d * (m : ℝ) ^ d)
          = (m : ℝ) ^ d * (N : ℝ) ^ d := by ring
        _ ≤ ((d.factorial : ℝ) * (Nat.choose (m + d) d : ℝ)) * (N : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hmdR hN_posR.le
        _ ≤ ((d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ (N * m)) : ℝ)) * (N : ℝ) ^ d := by
            refine mul_le_mul_of_nonneg_right ?_ hN_posR.le
            exact mul_le_mul_of_nonneg_left (hlower m) (Nat.cast_nonneg _)
    have hlim_le : (1 : ℝ) / (N : ℝ) ^ d ≤ Id :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend_sub hbound
    have hId_pos : (0 : ℝ) < Id := lt_of_lt_of_le (by positivity) hlim_le
    exact Int.cast_pos.mp hId_pos

end AmplePositivity

section CartierAndNefDevissage

private lemma nonempty_inv_tensor_eq_unit_iso {X : Scheme.{u}} (L M : InvertibleSheaf X)
    (h : LineBundleClass.mk M = (LineBundleClass.mk L)⁻¹) :
    Nonempty (L.dual.obj ≅ M.obj) := by
  have hmk : LineBundleClass.mk L.dual = LineBundleClass.mk M := by
    rw [← LineBundleClass.inv_mk, h]
  exact LineBundleClass.mk_eq_mk_iff.mp hmk

private lemma isZero_of_forall_stalk_subsingleton {X : Scheme.{u}} (F : X.Modules)
    (h : ∀ x : X, Subsingleton (F.presheaf.stalk x)) : IsZero F := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U s
  change s = 0
  refine TopCat.Presheaf.section_ext (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U s 0 fun x hx ↦ ?_
  have _ := h x
  exact Subsingleton.elim _ _

private lemma isEmpty_of_dim_lt_zero {T : Type*} [TopologicalSpace T]
    (h : topologicalKrullDim T < (0 : WithBot ℕ∞)) : IsEmpty T := by
  refine ⟨fun t ↦ ?_⟩
  have hne : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨closure {t}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim T := Order.krullDim_nonneg_iff.mpr hne
  exact not_lt_of_ge h0 h

/-- **Effective Cartier divisor restriction formula for `snapperIntersection`**:
on an integral proper `k`-variety `X` of dimension `d + 1`, if `s : Γ((Ls 0).obj, ⊤)` is nonzero
with zero-locus effective Cartier divisor `I`, then `(Ls 0 · ... · Ls d)` equals the Snapper
intersection of the remaining `d` bundles against `ι_* 𝒪_{V(I)}` (which vanishes if
`I = ⊤`). -/
theorem snapperIntersection_cons_isEffectiveCartier (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))] {d : ℕ}
    (hdim : X.varietyDim k = d + 1) (Ls : Fin (d + 1) → InvertibleSheaf X)
    {s : Γ((Ls 0).obj, ⊤)} (hs : s ≠ 0) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk (Ls 0))⁻¹ ∧
      snapperIntersection k (d + 1) Ls =
        snapperSheaf k (d + 1) d
          ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules))
          (Ls ∘ Fin.succ) := by
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨I, hI, hmk⟩ := (Ls 0).exists_isEffectiveCartier_of_ne_zero s hs
  refine ⟨I, hI, hmk, ?_⟩
  have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
  have _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have _ : (𝟙_ I.subscheme.Modules).IsCoherent := inferInstance
  have _ :
      ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι _
  have _ : I.sheaf.IsCoherent := by
    have _ : hI.toInvertibleSheaf.obj.IsFinitePresentation :=
      ((InvertibleSheaf.toFiniteLocallyFree X).obj hI.toInvertibleSheaf).property.2
    have _ : hI.toInvertibleSheaf.obj.IsCoherent :=
      (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr
        inferInstance
    exact Scheme.Modules.IsCoherent.of_iso (eqToIso hI.toInvertibleSheaf_obj)
  have hm_top : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim]
  rw [← snapperSheaf_unit_eq_snapperIntersection,
    snapperSheaf_succ k (d + 1) d (𝟙_ X.Modules) Ls]
  obtain ⟨e_dual⟩ := nonempty_inv_tensor_eq_unit_iso (Ls 0) hI.toInvertibleSheaf hmk
  have e_I : (Ls 0).dual.obj ⊗ 𝟙_ X.Modules ≅ I.sheaf :=
    ρ_ (Ls 0).dual.obj ≪≫ e_dual ≪≫ eqToIso hI.toInvertibleSheaf_obj
  rw [snapperSheaf_congr_iso k (d + 1) d e_I (Ls ∘ Fin.succ)]
  have hS := I.shortExact_toPushforwardSubscheme
  have hadd := snapperSheaf_eq_add_of_shortExact k hm_top d hS (Ls ∘ Fin.succ)
  change snapperSheaf k (d + 1) d (𝟙_ X.Modules) (Ls ∘ Fin.succ) =
    snapperSheaf k (d + 1) d I.sheaf (Ls ∘ Fin.succ) +
    snapperSheaf k (d + 1) d
      ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules))
      (Ls ∘ Fin.succ) at hadd
  linarith

/-- **Nefness dévissage on a proper `k`-scheme**: assuming `0 ≤ snapperIntersection k n Ms` holds
on every integral proper `k`-variety of dimension `n` for nef `Ms`, we get
`0 ≤ snapperSheaf k m n F Ls` for every proper `k`-scheme `X` (`topologicalKrullDim X ≤ m`),
every coherent sheaf `F` supported on a closed subset `Z` with `topologicalKrullDim Z ≤ n`, and
every nef tuple `Ls`. -/
theorem snapperSheaf_nonneg_of_isSupportedOn (k : Type u) [Field k] {n : ℕ}
    (hKleiman : ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [IsIntegral Y]
      [IsProper (Y ↘ Spec (.of k))], Y.varietyDim k = n →
      ∀ (Ms : Fin n → InvertibleSheaf Y), (∀ j, IsNefOver k (Ms j)) →
        0 ≤ snapperIntersection k n Ms)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (m : ℕ) (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞))
    (Z : Closeds X) (hZ : topologicalKrullDim (Z : Set X) ≤ (n : WithBot ℕ∞))
    (F : X.Modules) [F.IsCoherent] (hF : IsSupportedOn F Z)
    (Ls : Fin n → InvertibleSheaf X) (hLs : ∀ j, IsNefOver k (Ls j)) :
    0 ≤ snapperSheaf k m n F Ls := by
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  revert F
  refine WellFoundedLT.induction
    (motive := fun Z : Closeds X ↦ topologicalKrullDim (Z : Set X) ≤ (n : WithBot ℕ∞) →
      ∀ (F : X.Modules) [F.IsCoherent], IsSupportedOn F Z →
        0 ≤ snapperSheaf k m n F Ls)
    Z (fun Z ih hZ F _ hF ↦ ?_) hZ
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  let Z_red := (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
  let _ : Z_red.Over (Spec (.of k)) := ⟨iZ ≫ (X ↘ Spec (.of k))⟩
  have _ : iZ.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsLocallyNoetherian Z_red := LocallyOfFiniteType.isLocallyNoetherian iZ
  have _ : IsProper (Z_red ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (iZ ≫ (X ↘ Spec (.of k))))
  have _ : IsNoetherian Z_red := isNoetherian_of_finiteType (Z_red ↘ Spec (.of k))
  have _ : NoetherianSpace Z_red := inferInstance
  have hdimZ_le_m : topologicalKrullDim Z_red ≤ (m : WithBot ℕ∞) :=
    iZ.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hm
  suffices hred : ∀ (G : Z_red.Modules) [G.IsCoherent],
      0 ≤ snapperSheaf k m n G (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)) by
    obtain ⟨N, hN⟩ := exists_iterUnitKer_isZero_of_isSupportedOn F Z hF
    have hback : ∀ d : ℕ, d ≤ N →
        0 ≤ snapperSheaf k m n (iterUnitKer iZ F (N - d)) Ls := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero, snapperSheaf_isZero k m n hN Ls]
      | succ d ihd =>
        intro hd
        have hstep : N - (d + 1) + 1 = N - d := by omega
        have _ : (iterUnitKer iZ F (N - (d + 1))).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (d + 1))
        have _ : ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1)))).IsCoherent :=
          Scheme.Modules.instIsCoherentPullbackObj iZ _
        have _ : ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1))))).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        have _ : (iterUnitKer iZ F (N - (d + 1) + 1)).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (d + 1) + 1)
        have _ : (kernel ((Scheme.Modules.pullbackPushforwardAdjunction iZ).unit.app
            (iterUnitKer iZ F (N - (d + 1))))).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (d + 1) + 1)
        have _ : ((𝟭 X.Modules).obj (iterUnitKer iZ F (N - (d + 1)))).IsCoherent := ‹_›
        have _ : ((Scheme.Modules.pullback iZ ⋙ Scheme.Modules.pushforward iZ).obj
            (iterUnitKer iZ F (N - (d + 1)))).IsCoherent := ‹_›
        have hS := shortExact_iterUnitKer iZ F (N - (d + 1))
        have hX₁ : 0 ≤ snapperSheaf k m n (iterUnitKer iZ F (N - (d + 1) + 1)) Ls := by
          rw [hstep]; exact ihd (by omega)
        have hX₃ : 0 ≤ snapperSheaf k m n ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1))))) Ls := by
          rw [snapperSheaf_pushforward_of_isClosedImmersion k iZ]
          exact hred _
        have hadd := snapperSheaf_eq_add_of_shortExact k hm n hS Ls
        change snapperSheaf k m n (iterUnitKer iZ F (N - (d + 1))) Ls =
          snapperSheaf k m n (iterUnitKer iZ F (N - (d + 1) + 1)) Ls +
          snapperSheaf k m n ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1))))) Ls at hadd
        linarith
    have h0 := hback N le_rfl
    rwa [Nat.sub_self, iterUnitKer_zero] at h0
  intro G _
  have hiZ_mem (z : Z_red) : iZ z ∈ (Z : Set X) := by
    rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  by_cases hZne : (Z : Set X).Nonempty
  · by_cases hZirr : IsIrreducible (Z : Set X)
    · have _ : IsIntegral Z_red :=
        Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZirr
      have hdim_le : topologicalKrullDim Z_red ≤ topologicalKrullDim (Z : Set X) := by
        let f : Z_red → (Z : Set X) := fun z ↦ ⟨iZ z, hiZ_mem z⟩
        have hind : Topology.IsInducing f :=
          Topology.IsInducing.of_comp (iZ.continuous.subtype_mk hiZ_mem)
            continuous_subtype_val iZ.isClosedEmbedding.isInducing
        exact hind.topologicalKrullDim_le
      have hdim_le_n : Z_red.varietyDim k ≤ n := by
        have h1 : (Z_red.varietyDim k : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
          rw [← Scheme.topologicalKrullDim_eq_varietyDim k]
          exact hdim_le.trans hZ
        exact_mod_cast h1
      let Ls' : Fin n → InvertibleSheaf Z_red :=
        fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)
      change 0 ≤ snapperSheaf k m n G Ls'
      rcases lt_or_eq_of_le hdim_le_n with hlt | heq
      · have htop_lt : topologicalKrullDim ((⊤ : Closeds Z_red) : Set Z_red) <
            (n : WithBot ℕ∞) := by
          have h1 : topologicalKrullDim ((⊤ : Closeds Z_red) : Set Z_red) ≤
              topologicalKrullDim Z_red :=
            topologicalKrullDim_subspace_le Z_red _
          refine lt_of_le_of_lt h1 ?_
          rw [Scheme.topologicalKrullDim_eq_varietyDim k]
          exact_mod_cast hlt
        rw [snapperSheaf_eq_zero_of_isSupportedOn k hdimZ_le_m ⊤ htop_lt G
          (isSupportedOn_top G) Ls']
      · have hdimZ_le_n : topologicalKrullDim Z_red ≤ (n : WithBot ℕ∞) := by
          rw [Scheme.topologicalKrullDim_eq_varietyDim k, heq]
        rw [snapperSheaf_eq_genericRank_mul k hdimZ_le_m heq G Ls',
          snapperSheaf_cutoff_eq k hdimZ_le_m hdimZ_le_n n (𝟙_ Z_red.Modules) Ls',
          snapperSheaf_unit_eq_snapperIntersection]
        refine mul_nonneg (Int.natCast_nonneg _) (hKleiman Z_red heq Ls' ?_)
        exact fun j ↦ (hLs j).pullback iZ
    · have hnotpre : ¬ IsPreirreducible (Z : Set X) := fun hp ↦ hZirr ⟨hZne, hp⟩
      unfold IsPreirreducible at hnotpre
      push Not at hnotpre
      obtain ⟨u, v, hu, hv_open, hZu, hZv, huv⟩ := hnotpre
      let Z₁ : Closeds X := ⟨(Z : Set X) \ u, Z.isClosed.sdiff hu⟩
      let Z₂ : Closeds X := ⟨(Z : Set X) \ v, Z.isClosed.sdiff hv_open⟩
      have hZ₁_lt : Z₁ < Z := by
        refine lt_of_le_of_ne Set.sdiff_subset fun heq ↦ ?_
        obtain ⟨x, hxZ, hxu⟩ := hZu
        exact ((by rw [heq]; exact hxZ : x ∈ (Z₁ : Set X))).2 hxu
      have hZ₂_lt : Z₂ < Z := by
        refine lt_of_le_of_ne Set.sdiff_subset fun heq ↦ ?_
        obtain ⟨x, hxZ, hxv⟩ := hZv
        exact ((by rw [heq]; exact hxZ : x ∈ (Z₂ : Set X))).2 hxv
      have hZ₁_dim : topologicalKrullDim (Z₁ : Set X) ≤ (n : WithBot ℕ∞) :=
        (Topology.IsEmbedding.inclusion Set.sdiff_subset).isInducing.topologicalKrullDim_le.trans hZ
      have hZ₂_dim : topologicalKrullDim (Z₂ : Set X) ≤ (n : WithBot ℕ∞) :=
        (Topology.IsEmbedding.inclusion Set.sdiff_subset).isInducing.topologicalKrullDim_le.trans hZ
      let W₁ : Closeds Z_red :=
        ⟨iZ ⁻¹' (Z₁ : Set X), Z₁.isClosed.preimage iZ.continuous⟩
      let W₂ : Closeds Z_red :=
        ⟨iZ ⁻¹' (Z₂ : Set X), Z₂.isClosed.preimage iZ.continuous⟩
      have hW_union : W₁ ⊔ W₂ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        have hzZ : iZ z ∈ (Z : Set X) := hiZ_mem z
        by_cases hzu : iZ z ∈ u
        · right
          refine ⟨hzZ, fun hzv ↦ ?_⟩
          exact Set.notMem_empty (iZ z) (huv ▸ ⟨hzZ, hzu, hzv⟩)
        · left; exact ⟨hzZ, hzu⟩
      let i₁ := (Scheme.IdealSheafData.vanishingIdeal W₁).subschemeι
      let η₁ := (Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app G
      have _ : Epi η₁ := epi_unit_app_of_isClosedImmersion i₁ G
      have hS₁ : (ShortComplex.mk (kernel.ι η₁) η₁ (kernel.condition η₁)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel η₁) inferInstance inferInstance
      have _ : IsLocallyNoetherian (Scheme.IdealSheafData.vanishingIdeal W₁).subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian i₁
      have _ : ((Scheme.Modules.pullback i₁).obj G).IsCoherent :=
        Scheme.Modules.instIsCoherentPullbackObj i₁ G
      have _ : ((Scheme.Modules.pushforward i₁).obj
          ((Scheme.Modules.pullback i₁).obj G)).IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite i₁ _
      have _ : ((𝟭 Z_red.Modules).obj G).IsCoherent := ‹_›
      have _ :
          ((Scheme.Modules.pullback i₁ ⋙ Scheme.Modules.pushforward i₁).obj G).IsCoherent :=
        ‹_›
      have _ : (kernel η₁).IsCoherent := Scheme.Modules.instIsCoherentKernel η₁
      have hK_nonneg : 0 ≤ snapperSheaf k m n (kernel η₁)
          (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)) := by
        have hK_W₂ : IsSupportedOn (kernel η₁) W₂ :=
          isSupportedOn_kernel_unit_of_union hW_union G
        have hK_Z₂ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) Z₂ :=
          isSupportedOn_pushforward_of_isSupportedOn iZ hK_W₂ (Set.image_preimage_subset _ _)
        have _ : ((Scheme.Modules.pushforward iZ).obj (kernel η₁)).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        rw [← snapperSheaf_pushforward_of_isClosedImmersion k iZ]
        exact ih Z₂ hZ₂_lt hZ₂_dim
          ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) hK_Z₂
      have hQ_nonneg : 0 ≤ snapperSheaf k m n
          ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))
          (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)) := by
        have hQ_W₁ : IsSupportedOn
            ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G)) W₁ :=
          isSupportedOn_pushforward_of_isClosedImmersion i₁ _ W₁ (by
            rw [Scheme.IdealSheafData.range_subschemeι,
              Scheme.IdealSheafData.coe_support_vanishingIdeal])
        have hQ_Z₁ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))) Z₁ :=
          isSupportedOn_pushforward_of_isSupportedOn iZ hQ_W₁ (Set.image_preimage_subset _ _)
        have _ : ((Scheme.Modules.pushforward iZ).obj ((Scheme.Modules.pushforward i₁).obj
            ((Scheme.Modules.pullback i₁).obj G))).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        rw [← snapperSheaf_pushforward_of_isClosedImmersion k iZ]
        exact ih Z₁ hZ₁_lt hZ₁_dim _ hQ_Z₁
      have hadd := snapperSheaf_eq_add_of_shortExact k hdimZ_le_m n hS₁
        (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j))
      change snapperSheaf k m n G _ =
        snapperSheaf k m n (kernel η₁) _ +
        snapperSheaf k m n ((Scheme.Modules.pushforward i₁).obj
          ((Scheme.Modules.pullback i₁).obj G)) _ at hadd
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hZne
    have hZ_emp : IsEmpty Z_red :=
      ⟨fun z ↦ by have hz := hiZ_mem z; rw [hZne] at hz; exact hz⟩
    have hGzero : IsZero G := isZero_of_forall_stalk_subsingleton G fun z ↦ hZ_emp.elim z
    rw [snapperSheaf_isZero k m n hGzero]

end CartierAndNefDevissage

section SerreAmplenessCriterion

private lemma tensor_pushforward_closedPoint_nontrivial {X : Scheme.{u}} {y : X}
    (hy : IsClosed ({y} : Set X)) (E : InvertibleSheaf X) :
    ∃ t : Γ(E.obj ⊗ (Scheme.Modules.pushforward
        (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩).subschemeι).obj
        (𝟙_ (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩).subscheme.Modules), ⊤),
      t ≠ 0 := by
  let J := Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩
  let i := J.subschemeι
  let Y := J.subscheme
  have hsup : (J.support : Set X) = ({y} : Set X) := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
  have hY_nonempty : Nonempty Y := by
    obtain ⟨w, _⟩ : y ∈ Set.range i := by
      rw [Scheme.IdealSheafData.range_subschemeι, hsup]
      exact rfl
    exact ⟨w⟩
  have hY_sub : Subsingleton Y := by
    refine ⟨fun a b ↦ i.isClosedEmbedding.injective ?_⟩
    have ha : i a ∈ ({y} : Set X) := by
      rw [← hsup, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨a, rfl⟩
    have hb : i b ∈ ({y} : Set X) := by
      rw [← hsup, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨b, rfl⟩
    exact ha.trans hb.symm
  let _ : IsIntegral Y := by
    have hirr : IsIrreducible (⟨{y}, hy⟩ : Closeds X).carrier := isIrreducible_singleton
    exact Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hirr
  let y₀ : Y := Classical.arbitrary Y
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y₀) isOpen_univ
  have hUtop : U = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim z y₀ ▸ hyU
  have htop_aff : IsAffineOpen (⊤ : Y.Opens) := hUtop ▸ hU
  let _ : IsAffine (⊤ : Y.Opens).toScheme := htop_aff
  let _ : IsAffine Y := IsAffine.of_isIso Y.topIso.inv
  let E_flf : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj E
  let eProj := FiniteLocallyFreeSheaf.tensorPushforwardUnitIso i E_flf
  let L' : InvertibleSheaf Y := (InvertibleSheaf.pullback i).obj E
  obtain ⟨V', t', hyV'⟩ := Scheme.Modules.exists_mem_trivialization L'.obj y₀
  have hV'top : V' = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim z y₀ ▸ hyV'
  let gen : Γ(L'.obj, ⊤) := L'.obj.presheaf.map (eqToHom hV'top.symm).op
    (Scheme.Modules.trivializationGenerator L'.obj t')
  have hgen_nv : L'.obj.nonvanishingLocus gen = ⊤ := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator, hV'top, inf_idem]
  have hgen_ne : gen ≠ 0 := by
    intro h0
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hgen_nv
    have := hgen_nv ▸ Opens.mem_top y₀
    exact this
  let ePull : ((FiniteLocallyFreeSheaf.pullback i).obj E_flf).obj ≅ L'.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E_flf)
  let eAll := eProj ≪≫ (Scheme.Modules.pushforward i).mapIso ePull
  refine ⟨eAll.inv.app ⊤ gen, fun h0 ↦ hgen_ne ?_⟩
  have h1 := congrArg (eAll.hom.app ⊤) h0
  rw [map_zero] at h1
  change (eAll.inv ≫ eAll.hom).app ⊤ gen = 0 at h1
  rwa [eAll.inv_hom_id, Scheme.Modules.Hom.id_app] at h1

private lemma closedPoint_mem_of_nonempty_open {X : Scheme.{u}} [JacobsonSpace X]
    (x₀ : X) (V : X.Opens) (hx₀ : x₀ ∈ V) :
    ∃ y : X, y ∈ V ∧ y ∈ closure ({x₀} : Set X) ∧ IsClosed ({y} : Set X) := by
  let S : Set X := closure ({x₀} : Set X) ∩ (V : Set X)
  have hSne : S.Nonempty := ⟨x₀, subset_closure rfl, hx₀⟩
  obtain ⟨y, ⟨hy_cl, hyV⟩, hy_closed⟩ := nonempty_inter_closedPoints hSne
    (isClosed_closure.isLocallyClosed.inter V.isOpen.isLocallyClosed)
  exact ⟨y, hyV, hy_cl, hy_closed⟩

private lemma idealSheaf_sup_eq_top_of_disjoint {X : Scheme.{u}} (Z₁ Z₂ : Closeds X)
    (hdisj : (Z₁ : Set X) ∩ (Z₂ : Set X) = ∅) :
    Scheme.IdealSheafData.vanishingIdeal Z₁ ⊔
      Scheme.IdealSheafData.vanishingIdeal Z₂ = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_sup,
    ← SetLike.coe_set_eq, Closeds.coe_inf, Closeds.coe_bot]
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact hdisj

private noncomputable def skyscraperResidueFieldIsoPushforward {X : Scheme.{u}} (z : X) :
    Scheme.skyscraperResidueField z ≅
      (Scheme.Modules.pushforward (X.fromSpecResidueField z)).obj
        (𝟙_ (Spec (X.residueField z)).Modules) := by
  let K : X.Modules :=
    (Scheme.Modules.pushforward (X.fromSpecResidueField z)).obj
      (𝟙_ (Spec (X.residueField z)).Modules)
  classical
  let hIsoInj {U : X.Opens} (hz : z ∈ U) :
      Function.Injective (X.residueFieldSectionsIso z hz).hom.hom :=
    (ConcreteCategory.bijective_of_isIso (X.residueFieldSectionsIso z hz).hom).1
  let hSubK {U : X.Opens} (hz : z ∉ U) : Subsingleton Γ(K, U) := by
    have hpre : X.fromSpecResidueField z ⁻¹ᵁ U = ⊥ := by
      rw [← Opens.coe_eq_empty, Scheme.Hom.coe_preimage, Set.preimage_eq_empty_iff,
        Scheme.range_fromSpecResidueField, Set.disjoint_singleton_right]
      exact hz
    have hsub : Subsingleton Γ(Spec (X.residueField z), X.fromSpecResidueField z ⁻¹ᵁ U) :=
      CommRingCat.subsingleton_of_isTerminal
        ((Spec (X.residueField z)).sheaf.isTerminalOfEqEmpty hpre)
    exact hsub
  let fTo (U : X.Opens) : Γ(Scheme.skyscraperResidueField z, U) →+ Γ(K, U) :=
    if hz : z ∈ U then
      AddMonoidHom.comp
        (X.residueFieldSectionsIso z hz).inv.hom.toAddMonoidHom
        (Scheme.skyscraperResidueFieldEquiv z hz).toAddMonoidHom
    else 0
  have hfTo_eq {U : X.Opens} (hz : z ∈ U) (s : Γ(Scheme.skyscraperResidueField z, U)) :
      (X.residueFieldSectionsIso z hz).hom (fTo U s) =
        Scheme.skyscraperResidueFieldEquiv z hz s := by
    dsimp only [fTo]; simp only [hz, ↓reduceDIte]
    exact ConcreteCategory.congr_hom (X.residueFieldSectionsIso z hz).inv_hom_id _
  let toK : Scheme.skyscraperResidueField z ⟶ K :=
    ⟨PresheafOfModules.homMk
      { app U := AddCommGrpCat.ofHom (fTo U.unop)
        naturality {U V} i := by
          ext s
          let s' : Γ(Scheme.skyscraperResidueField z, U.unop) := s
          change fTo V.unop ((Scheme.skyscraperResidueField z).presheaf.map i.unop.op s') =
            K.presheaf.map i.unop.op (fTo U.unop s')
          by_cases hz : z ∈ V.unop
          · apply hIsoInj hz
            rw [hfTo_eq hz, Scheme.skyscraperResidueFieldEquiv_map z i.unop hz,
              ← hfTo_eq (i.unop.le hz) s']
            symm
            change ((Spec (X.residueField z)).presheaf.map
                ((Opens.map (X.fromSpecResidueField z).base).map i.unop).op ≫
              (X.residueFieldSectionsIso z hz).hom) (fTo U.unop s') = _
            rw [Scheme.residueFieldSectionsIso_map z hz (i.unop.le hz)]
          · have _ := hSubK hz
            exact Subsingleton.elim _ _ }
      (fun U r s ↦ by
        let r' : Γ(X, U.unop) := r
        let s' : Γ(Scheme.skyscraperResidueField z, U.unop) := s
        change fTo U.unop (r' • s') = r' • fTo U.unop s'
        by_cases hz : z ∈ U.unop
        · apply hIsoInj hz
          rw [hfTo_eq hz, Scheme.skyscraperResidueFieldEquiv_smul]
          symm
          change (X.residueFieldSectionsIso z hz).hom
            ((X.fromSpecResidueField z).app U.unop r' *
              (id (fTo U.unop s') :
                Γ(Spec (X.residueField z), X.fromSpecResidueField z ⁻¹ᵁ U.unop))) = _
          rw [map_mul, ← ConcreteCategory.comp_apply,
            Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom]
          exact congrArg (_ * ·) (hfTo_eq hz s')
        · have _ := hSubK hz
          exact Subsingleton.elim _ _)⟩
  let fFrom (U : X.Opens) : Γ(K, U) →+ Γ(Scheme.skyscraperResidueField z, U) :=
    if hz : z ∈ U then
      AddMonoidHom.comp
        (Scheme.skyscraperResidueFieldEquiv z hz).symm.toAddMonoidHom
        (X.residueFieldSectionsIso z hz).hom.hom.toAddMonoidHom
    else 0
  have hfFrom_eq {U : X.Opens} (hz : z ∈ U) (s : Γ(K, U)) :
      Scheme.skyscraperResidueFieldEquiv z hz (fFrom U s) =
        (X.residueFieldSectionsIso z hz).hom s := by
    dsimp only [fFrom]; simp only [hz, ↓reduceDIte]
    exact (Scheme.skyscraperResidueFieldEquiv z hz).apply_symm_apply _
  let fromK : K ⟶ Scheme.skyscraperResidueField z :=
    ⟨PresheafOfModules.homMk
      { app U := AddCommGrpCat.ofHom (fFrom U.unop)
        naturality {U V} i := by
          ext s
          let s' : Γ(K, U.unop) := s
          change fFrom V.unop (K.presheaf.map i.unop.op s') =
            (Scheme.skyscraperResidueField z).presheaf.map i.unop.op (fFrom U.unop s')
          by_cases hz : z ∈ V.unop
          · apply (Scheme.skyscraperResidueFieldEquiv z hz).injective
            rw [hfFrom_eq hz, Scheme.skyscraperResidueFieldEquiv_map z i.unop hz,
              hfFrom_eq (i.unop.le hz)]
            change ((Spec (X.residueField z)).presheaf.map
                ((Opens.map (X.fromSpecResidueField z).base).map i.unop).op ≫
              (X.residueFieldSectionsIso z hz).hom) s' = _
            rw [Scheme.residueFieldSectionsIso_map z hz (i.unop.le hz)]
          · have _ := Scheme.subsingleton_skyscraperResidueField z hz
            exact Subsingleton.elim _ _ }
      (fun U r s ↦ by
        let r' : Γ(X, U.unop) := r
        let s' : Γ(K, U.unop) := s
        change fFrom U.unop (r' • s') = r' • fFrom U.unop s'
        by_cases hz : z ∈ U.unop
        · apply (Scheme.skyscraperResidueFieldEquiv z hz).injective
          rw [hfFrom_eq hz, Scheme.skyscraperResidueFieldEquiv_smul, hfFrom_eq hz]
          change (X.residueFieldSectionsIso z hz).hom
            ((X.fromSpecResidueField z).app U.unop r' *
              (id s' : Γ(Spec (X.residueField z), X.fromSpecResidueField z ⁻¹ᵁ U.unop))) = _
          rw [map_mul, ← ConcreteCategory.comp_apply,
            Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom]
          rfl
        · have _ := Scheme.subsingleton_skyscraperResidueField z hz
          exact Subsingleton.elim _ _)⟩
  refine ⟨toK, fromK, ?_, ?_⟩
  · refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    change fFrom U (fTo U s) = s
    by_cases hz : z ∈ U
    · apply (Scheme.skyscraperResidueFieldEquiv z hz).injective
      rw [hfFrom_eq hz, hfTo_eq hz]
    · have _ := Scheme.subsingleton_skyscraperResidueField z hz
      exact Subsingleton.elim _ _
  · refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    change fTo U (fFrom U s) = s
    by_cases hz : z ∈ U
    · apply hIsoInj hz
      rw [hfTo_eq hz, hfFrom_eq hz]
    · have _ := hSubK hz
      exact Subsingleton.elim _ _

/-- **Serre's cohomological ampleness criterion**: on a proper scheme `X` over a field `k`, an
invertible sheaf `H` is ample if for every coherent sheaf `F : X.Modules`, `H^1(X, F ⊗ H^{⊗ m})`
vanishes for `m ≫ 0`. -/
theorem isAmple_of_serre_vanishing (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {H : InvertibleSheaf X}
    (hserre : ∀ (F : X.Modules) [F.IsCoherent], ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Subsingleton (Scheme.Modules.Cohomology (F ⊗ (H.npow m).obj) 1)) :
    H.IsAmple := by
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  have _ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  rw [InvertibleSheaf.isAmple_iff]
  refine ⟨QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k)), fun x₀ ↦ ?_⟩
  obtain ⟨V₀, tV₀, hx₀V₀⟩ := Scheme.Modules.exists_mem_trivialization H.obj x₀
  obtain ⟨V, hV_aff, hx₀V, hVV₀⟩ := exists_isAffineOpen_mem_and_subset hx₀V₀
  have hVV₀' : V ≤ V₀ := hVV₀
  let tV : Γ(H.obj, V) :=
    H.obj.presheaf.map (homOfLE hVV₀').op (Scheme.Modules.trivializationGenerator H.obj tV₀)
  have htV_nv : H.obj.nonvanishingLocus tV = V := by
    dsimp only [tV]
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact inf_eq_left.mpr hVV₀
  obtain ⟨y, hyV, hy_cl, hy_closed⟩ := closedPoint_mem_of_nonempty_open x₀ V hx₀V
  let Z : Closeds X := ⟨(V : Set X)ᶜ, V.isOpen.isClosed_compl⟩
  let Yclosed : Closeds X := ⟨{y}, hy_closed⟩
  let IZ := Scheme.IdealSheafData.vanishingIdeal Z
  let J := Scheme.IdealSheafData.vanishingIdeal Yclosed
  let qMap : 𝟙_ X.Modules ⟶
      (Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit J.subschemeι.toRingCatSheafHom
  let ψ : IZ.sheaf ⟶
      (Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules) :=
    IZ.sheafι ≫ qMap
  have hIJ_top : IZ ⊔ J = ⊤ := idealSheaf_sup_eq_top_of_disjoint Z Yclosed (by
    ext w
    change (w ∈ (V : Set X)ᶜ ∧ w ∈ ({y} : Set X)) ↔ False
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_singleton_iff, iff_false, not_and]
    rintro hnw rfl
    exact hnw hyV)
  have hEpi_ψ : Epi ψ := by
    refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens ψ fun U hU b ↦ ?_
    have hsurjJ : Function.Surjective (J.subschemeι.app U) :=
      J.subschemeι_app_surjective ⟨U, hU⟩
    obtain ⟨a, ha⟩ := hsurjJ b
    let Ua : X.affineOpens := ⟨U, hU⟩
    have h1_mem : (1 : Γ(X, U)) ∈ IZ.ideal Ua ⊔ J.ideal Ua := by
      have heq : IZ.ideal Ua ⊔ J.ideal Ua = ⊤ := by
        change (IZ.ideal ⊔ J.ideal) Ua = ⊤
        rw [← Scheme.IdealSheafData.ideal_sup (I := IZ) (J := J), hIJ_top]; rfl
      rw [heq]; trivial
    obtain ⟨iU, hiU, jU, hjU, hij⟩ := Submodule.mem_sup.mp h1_mem
    have hiU_sec : iU * a ∈ IZ.sections U := by
      rw [IZ.sections_eq_ideal Ua]
      exact (IZ.ideal Ua).mul_mem_right a hiU
    refine ⟨IZ.sectionMk (iU * a) hiU_sec, ?_⟩
    change qMap.app U (IZ.sheafι.app U (IZ.sectionMk (iU * a) hiU_sec)) = b
    rw [IZ.sheafι_app_sectionMk]
    have hj0 : J.subschemeι.app U jU = 0 :=
      (J.mem_sections_iff).mp ((J.sections_eq_ideal Ua).symm ▸ hjU)
    have hq_apply : qMap.app U (iU * a) = J.subschemeι.app U (iU * a) := rfl
    rw [hq_apply, map_mul]
    have hi_one : J.subschemeι.app U iU = 1 := by
      have hsum := congrArg (J.subschemeι.app U) hij
      rw [map_add, map_one, hj0, add_zero] at hsum
      exact hsum
    rw [hi_one, one_mul, ha]
  have _ : IsLocallyNoetherian IZ.subscheme := LocallyOfFiniteType.isLocallyNoetherian IZ.subschemeι
  have _ : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have _ : (𝟙_ X.Modules).IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr
      inferInstance
  have _ : IZ.sheaf.IsCoherent := by
    let S_IZ : ShortComplex X.Modules :=
      ShortComplex.mk IZ.sheafι
        (SheafOfModules.unitToPushforwardObjUnit IZ.subschemeι.toRingCatSheafHom)
        IZ.sheafι_toPushforwardSubscheme
    let hS_IZ : S_IZ.ShortExact := IZ.shortExact_toPushforwardSubscheme
    have _ : (𝟙_ IZ.subscheme.Modules).IsCoherent :=
      (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr
        inferInstance
    have _ : S_IZ.X₃.IsCoherent :=
      Scheme.Modules.isCoherent_pushforward_of_isFinite IZ.subschemeι _
    have _ : (kernel S_IZ.g).IsCoherent := Scheme.Modules.instIsCoherentKernel S_IZ.g
    exact @Scheme.Modules.IsCoherent.of_iso X (kernel S_IZ.g) IZ.sheaf
      (hS_IZ.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)).symm ‹_›
  have _ :
      ((Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules)).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite J.subschemeι _
  have _ : (kernel ψ).IsCoherent := Scheme.Modules.instIsCoherentKernel ψ
  obtain ⟨m₀, hm₀⟩ := hserre (kernel ψ)
  let m : ℕ := max m₀ 1
  have hm_ge : m₀ ≤ m := le_max_left _ _
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  let E : InvertibleSheaf X := H.npow m
  let E_flf : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj E
  have _ : E.obj.IsLocallyFree := E_flf.property.1
  have _ : E.obj.IsFiniteType := inferInstanceAs E_flf.obj.IsFiniteType
  have hvan : Subsingleton (Scheme.Modules.Cohomology (E.obj ⊗ kernel ψ) 1) := by
    have hvanR := hm₀ m hm_ge
    let eSwap : (kernel ψ) ⊗ E.obj ≅ E.obj ⊗ (kernel ψ) := β_ (kernel ψ) E.obj
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eSwap 1).surjective.subsingleton
  have hS_ψ : (ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel ψ) inferInstance hEpi_ψ
  have hSE_ψ := Scheme.Modules.shortExact_map_tensorLeft E.obj hS_ψ
  have hsurj_Eψ : Function.Surjective (Scheme.Modules.Hom.app (E.obj ◁ ψ) ⊤) :=
    Scheme.Modules.sections_surjective hSE_ψ hvan
  obtain ⟨tQ, htQ_ne⟩ := tensor_pushforward_closedPoint_nontrivial hy_closed E
  obtain ⟨s₀, hs₀⟩ := hsurj_Eψ tQ
  let s : Γ(E.obj, ⊤) := ((E.obj ◁ IZ.sheafι) ≫ (ρ_ E.obj).hom).app ⊤ s₀
  have htQ_from_s : ((ρ_ E.obj).inv ≫ E.obj ◁ qMap).app ⊤ s = tQ := by
    dsimp only [s]
    change (E.obj ◁ IZ.sheafι ≫ (ρ_ E.obj).hom ≫
      (ρ_ E.obj).inv ≫ E.obj ◁ qMap).app ⊤ s₀ = tQ
    rw [Iso.hom_inv_id_assoc]
    have hcomp : (E.obj ◁ IZ.sheafι ≫ E.obj ◁ qMap :
        E.obj ⊗ IZ.sheaf ⟶ E.obj ⊗ _) = E.obj ◁ ψ :=
      (MonoidalCategory.whiskerLeft_comp E.obj IZ.sheafι qMap).symm
    rw [hcomp]
    exact hs₀
  have hy_mem_s : y ∈ E.obj.nonvanishingLocus s := by
    by_contra hy_nmem
    obtain ⟨W₀, tW₀, hyW₀⟩ := Scheme.Modules.exists_mem_trivialization E.obj y
    obtain ⟨W, hW_aff, hyW, hWW₀⟩ := exists_isAffineOpen_mem_and_subset hyW₀
    have hWW₀' : W ≤ W₀ := hWW₀
    let uW : Γ(E.obj, W) :=
      E.obj.presheaf.map (homOfLE hWW₀').op (Scheme.Modules.trivializationGenerator E.obj tW₀)
    have huW_nv : E.obj.nonvanishingLocus uW = W := by
      dsimp only [uW]
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact inf_eq_left.mpr hWW₀
    obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus huW_nv.ge
      (E.obj.presheaf.map W.leTop.op s)
    have hr_nmem : y ∉ X.basicOpen r := by
      intro hyr
      apply hy_nmem
      have hy_res : y ∈ E.obj.nonvanishingLocus (E.obj.presheaf.map W.leTop.op s) := by
        rw [← hr, Scheme.Modules.nonvanishingLocus_smul, huW_nv]
        exact ⟨hyr, hyW⟩
      rw [Scheme.Modules.nonvanishingLocus_map] at hy_res
      exact hy_res.2
    have hr_prime : r ∈ (hW_aff.primeIdealOf ⟨y, hyW⟩).asIdeal := by
      by_contra hr_not; apply hr_nmem
      have hy_pre : hW_aff.primeIdealOf ⟨y, hyW⟩ ∈ PrimeSpectrum.basicOpen r :=
        (PrimeSpectrum.mem_basicOpen r _).mpr hr_not
      rw [← hW_aff.fromSpec_preimage_basicOpen r] at hy_pre
      change hW_aff.fromSpec (hW_aff.primeIdealOf ⟨y, hyW⟩) ∈ X.basicOpen r at hy_pre
      rwa [hW_aff.fromSpec_primeIdealOf] at hy_pre
    let Wa : X.affineOpens := ⟨W, hW_aff⟩
    have hr_J : r ∈ J.ideal Wa := by
      have hJ_eq :
          J = Scheme.IdealSheafData.vanishingIdeal ⟨closure {y}, isClosed_closure⟩ :=
        congrArg Scheme.IdealSheafData.vanishingIdeal (Closeds.ext hy_closed.closure_eq.symm)
      rw [hJ_eq, Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal y Wa hyW]
      exact hr_prime
    have hr_zero : J.subschemeι.app W r = 0 :=
      J.mem_sections_iff.mp ((J.sections_eq_ideal Wa).symm ▸ hr_J)
    let eProj := FiniteLocallyFreeSheaf.tensorPushforwardUnitIso J.subschemeι E_flf
    let φQ : E.obj ⟶ (Scheme.Modules.pushforward J.subschemeι).obj
        ((FiniteLocallyFreeSheaf.pullback J.subschemeι).obj E_flf).obj :=
      (ρ_ E.obj).inv ≫ (E.obj ◁ qMap) ≫ eProj.hom
    have hnatW := φQ.mapPresheaf.naturality_apply W.leTop.op s
    change φQ.app W (E.obj.presheaf.map W.leTop.op s) =
      ((Scheme.Modules.pushforward J.subschemeι).obj _).presheaf.map W.leTop.op
        (φQ.app ⊤ s) at hnatW
    have hW_zero : φQ.app W (E.obj.presheaf.map W.leTop.op s) = 0 := by
      rw [← hr, Scheme.Modules.Hom.app_smul]
      change (J.subschemeι.app W r) •
        (show Γ((FiniteLocallyFreeSheaf.pullback J.subschemeι).obj E_flf |>.obj,
          J.subschemeι ⁻¹ᵁ W) from φQ.app W uW) = 0
      rw [hr_zero, zero_smul]
    have htop_res : ((Scheme.Modules.pushforward J.subschemeι).obj
        ((FiniteLocallyFreeSheaf.pullback J.subschemeι).obj E_flf).obj).presheaf.map
        W.leTop.op (φQ.app ⊤ s) = 0 := hnatW.symm.trans hW_zero
    have hJsup : (J.support : Set X) = ({y} : Set X) := by
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
    have hpreW : J.subschemeι ⁻¹ᵁ W = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_y : J.subschemeι z = y := by
        have hz : J.subschemeι z ∈ (J.support : Set X) := by
          rw [← Scheme.IdealSheafData.range_subschemeι]
          exact ⟨z, rfl⟩
        rw [hJsup] at hz
        exact hz
      change J.subschemeι z ∈ W
      rw [hz_y]; exact hyW
    have heq0 : φQ.app ⊤ s = 0 := by
      let G := ((FiniteLocallyFreeSheaf.pullback J.subschemeι).obj E_flf).obj
      have hinj : Function.Injective
          (((Scheme.Modules.pushforward J.subschemeι).obj G).presheaf.map W.leTop.op) := by
        have hiso : IsIso
            (((Scheme.Modules.pushforward J.subschemeι).obj G).presheaf.map W.leTop.op) := by
          change IsIso (G.presheaf.map ((Opens.map J.subschemeι.base).map W.leTop).op)
          have hid : ((Opens.map J.subschemeι.base).map W.leTop).op =
              (eqToIso hpreW).op.hom := Subsingleton.elim _ _
          rw [hid]
          exact (G.presheaf.mapIso (eqToIso hpreW).op).isIso_hom
        exact (ConcreteCategory.bijective_of_isIso _).1
      exact hinj (htop_res.trans (map_zero _).symm)
    have htQ0 : tQ = 0 := by
      rw [← htQ_from_s]
      have heq1 : eProj.hom.app ⊤ (((ρ_ E.obj).inv ≫ E.obj ◁ qMap).app ⊤ s) = 0 := heq0
      have h2 := congrArg (eProj.inv.app ⊤) heq1
      rw [map_zero] at h2
      change
        (eProj.hom ≫ eProj.inv).app ⊤ (((ρ_ E.obj).inv ≫ E.obj ◁ qMap).app ⊤ s) = 0 at h2
      rwa [eProj.hom_inv_id, Scheme.Modules.Hom.id_app] at h2
    exact htQ_ne htQ0
  have hx₀_mem_s : x₀ ∈ E.obj.nonvanishingLocus s := by
    by_contra hx₀_nmem
    have hsub : closure ({x₀} : Set X) ⊆ (E.obj.nonvanishingLocus s : Set X)ᶜ :=
      (E.obj.nonvanishingLocus s).isOpen.isClosed_compl.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hx₀_nmem)
    exact hsub hy_cl hy_mem_s
  have hsub_V : E.obj.nonvanishingLocus s ≤ V := by
    intro z hz_s
    by_contra hz_V
    have hzZ : z ∈ (Z : Set X) := hz_V
    obtain ⟨φ, hφ⟩ := exists_skyscraperResidueFieldHom_ne_zero (M := E.obj) z
    let E_flf : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj E
    let adj := @tensorLeftAdjunction X.Modules _ _ E_flf.dual.obj E_flf.obj
      (FiniteLocallyFreeSheaf.exactPairingDualObj E_flf)
    have hzero_comp : ((E.obj ◁ IZ.sheafι) ≫ (ρ_ E.obj).hom) ≫ φ = 0 := by
      have hker : IZ ≤ (X.fromSpecResidueField z).ker :=
        Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (X.fromSpecResidueField z) (by
          rw [Scheme.range_fromSpecResidueField]
          exact Set.singleton_subset_iff.mpr hzZ)
      let liftZ := IsClosedImmersion.lift IZ.subschemeι (X.fromSpecResidueField z)
        ((IZ.ker_subschemeι).symm ▸ hker)
      have hliftZ : liftZ ≫ IZ.subschemeι = X.fromSpecResidueField z :=
        IsClosedImmersion.lift_fac _ _ _
      let eSky := skyscraperResidueFieldIsoPushforward z
      let K := (Scheme.Modules.pushforward (X.fromSpecResidueField z)).obj
        (𝟙_ (Spec (X.residueField z)).Modules)
      let ιIZ : IZ.sheaf ⟶ 𝟙_ X.Modules := IZ.sheafι
      let α : 𝟙_ X.Modules ⟶ E_flf.dual.obj ⊗ K :=
        adj.homEquiv (𝟙_ X.Modules) K ((ρ_ E_flf.obj).hom ≫ φ ≫ eSky.hom)
      let eDual := FiniteLocallyFreeSheaf.tensorPushforwardUnitIso (X.fromSpecResidueField z)
        E_flf.dual
      have hIZ_α : ιIZ ≫ α ≫ eDual.hom = 0 := by
        refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
        let r : Γ(X, U) := ιIZ.app U t
        let oneU : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
        have hr1 : ιIZ.app U t = r • oneU :=
          (smul_eq_mul r 1).trans (mul_one r) |>.symm
        have hact : (α ≫ eDual.hom).app U (ιIZ.app U t) =
            ((X.fromSpecResidueField z).app U r) •
              (show Γ(((FiniteLocallyFreeSheaf.pullback (X.fromSpecResidueField z)).obj
                E_flf.dual).obj, X.fromSpecResidueField z ⁻¹ᵁ U) from
                  (α ≫ eDual.hom).app U oneU) := by
          rw [hr1, Scheme.Modules.Hom.app_smul]; rfl
        by_cases hzU : z ∈ U
        · have ht_sec : ιIZ.app U t ∈ IZ.sections U := IZ.sheafι_app_mem U t
          have hsub_zero : IZ.subschemeι.app U (ιIZ.app U t) = 0 :=
            IZ.mem_sections_iff.mp ht_sec
          have hz_zero : (X.fromSpecResidueField z).app U r = 0 := by
            have hcmp : (liftZ ≫ IZ.subschemeι).app U r = 0 := by
              rw [Scheme.Hom.comp_app]
              change liftZ.app (IZ.subschemeι ⁻¹ᵁ U) (IZ.subschemeι.app U (ιIZ.app U t)) = 0
              rw [hsub_zero, map_zero]
            rw [← hliftZ]; exact hcmp
          change (α ≫ eDual.hom).app U (ιIZ.app U t) = _
          rw [hact, hz_zero, zero_smul]; rfl
        · have hpre : X.fromSpecResidueField z ⁻¹ᵁ U = ⊥ := by
            rw [← Opens.coe_eq_empty, Scheme.Hom.coe_preimage, Set.preimage_eq_empty_iff,
              Scheme.range_fromSpecResidueField, Set.disjoint_singleton_right]
            exact hzU
          have hsub :
              Subsingleton Γ(Spec (X.residueField z), X.fromSpecResidueField z ⁻¹ᵁ U) :=
            CommRingCat.subsingleton_of_isTerminal
              ((Spec (X.residueField z)).sheaf.isTerminalOfEqEmpty hpre)
          have hz_zero : (X.fromSpecResidueField z).app U r = 0 := Subsingleton.elim _ _
          change (α ≫ eDual.hom).app U (ιIZ.app U t) = _
          rw [hact, hz_zero, zero_smul]; rfl
      have hIZ_α' : ιIZ ≫ α = 0 := by
        rw [← cancel_mono eDual.hom, Category.assoc, hIZ_α, Limits.zero_comp]
      let g0 : E_flf.obj ⊗ 𝟙_ X.Modules ⟶ K := (ρ_ E_flf.obj).hom ≫ φ ≫ eSky.hom
      have hmate : adj.homEquiv IZ.sheaf K ((tensorLeft E_flf.obj).map ιIZ ≫ g0) = 0 := by
        rw [adj.homEquiv_naturality_left]; exact hIZ_α'
      have hsymm0 : (adj.homEquiv IZ.sheaf K).symm (0 : IZ.sheaf ⟶ _) = 0 := by
        rw [Adjunction.homEquiv_symm_apply, Functor.map_zero, Limits.zero_comp]
      have hzero' : (tensorLeft E_flf.obj).map ιIZ ≫ g0 = 0 :=
        ((adj.homEquiv IZ.sheaf K).eq_symm_apply.mpr hmate).trans hsymm0
      have hzero_sky : (((E.obj ◁ IZ.sheafι) ≫ (ρ_ E.obj).hom) ≫ φ) ≫ eSky.hom = 0 := by
        rw [Category.assoc, Category.assoc]; exact hzero'
      exact (cancel_mono eSky.hom).mp (hzero_sky.trans (Limits.zero_comp).symm)
    have hφ_s : φ.app ⊤ s = 0 := by
      dsimp only [s]
      change (((E.obj ◁ IZ.sheafι) ≫ (ρ_ E.obj).hom) ≫ φ).app ⊤ s₀ = 0
      rw [hzero_comp, Scheme.Modules.Hom.zero_app]; rfl
    apply hφ
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    by_cases hzU : z ∈ U
    · let W := U ⊓ E.obj.nonvanishingLocus s
      let iWU : W ⟶ U := homOfLE inf_le_left
      let iWt : W ⟶ ⊤ := W.leTop
      have hzW : z ∈ W := ⟨hzU, hz_s⟩
      have hW_nv : W ≤ E.obj.nonvanishingLocus (E.obj.presheaf.map iWt.op s) := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl inf_le_right
      obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hW_nv
        (E.obj.presheaf.map iWU.op t)
      have hnatU := φ.mapPresheaf.naturality_apply iWU.op t
      have hnatTop := φ.mapPresheaf.naturality_apply iWt.op s
      have hW0 : φ.app W (E.obj.presheaf.map iWU.op t) = 0 := by
        rw [← hr, Scheme.Modules.Hom.app_smul]
        have heq : φ.app W (E.obj.presheaf.map iWt.op s) =
            (Scheme.skyscraperResidueField z).presheaf.map iWt.op (φ.app ⊤ s) := by
          simpa using hnatTop
        rw [heq, hφ_s, map_zero, smul_zero]
      have hres_t : (Scheme.skyscraperResidueField z).presheaf.map iWU.op (φ.app U t) = 0 := by
        have heq : (Scheme.skyscraperResidueField z).presheaf.map iWU.op (φ.app U t) =
            φ.app W (E.obj.presheaf.map iWU.op t) := by
          simpa using hnatU.symm
        exact heq.trans hW0
      exact (Scheme.skyscraperResidueField_map_bijective z iWU hzW).1
        (hres_t.trans (map_zero _).symm)
    · have _ := Scheme.subsingleton_skyscraperResidueField z hzU
      exact Subsingleton.elim _ _
  let uV : Γ(E.obj, V) := H.npowSection m V tV
  have huV_nv : E.obj.nonvanishingLocus uV = V := by
    rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos H hm_pos V tV, htV_nv]
  obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus huV_nv.ge
    (E.obj.presheaf.map V.leTop.op s)
  have hs_basic : E.obj.nonvanishingLocus s = X.basicOpen f := by
    calc
      E.obj.nonvanishingLocus s
          = V ⊓ E.obj.nonvanishingLocus s := (inf_eq_right.mpr hsub_V).symm
      _ = E.obj.nonvanishingLocus (E.obj.presheaf.map V.leTop.op s) :=
          (Scheme.Modules.nonvanishingLocus_map V.leTop s).symm
      _ = E.obj.nonvanishingLocus (f • uV) := congrArg _ hf.symm
      _ = X.basicOpen f ⊓ E.obj.nonvanishingLocus uV :=
          Scheme.Modules.nonvanishingLocus_smul f uV
      _ = X.basicOpen f ⊓ V := by rw [huV_nv]
      _ = X.basicOpen f := inf_eq_left.mpr (X.basicOpen_le f)
  exact ⟨m, hm_pos, E, InvertibleSheaf.mk_npow H m, s, hx₀_mem_s,
    hs_basic ▸ hV_aff.basicOpen f⟩

end SerreAmplenessCriterion

end AlgebraicGeometry
