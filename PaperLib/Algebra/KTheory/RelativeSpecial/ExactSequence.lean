module

public import PaperLib.Algebra.KTheory.RelativeSpecial.Basic
public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2

import PaperLib.LinearAlgebra.GeneralLinearGroup.GeneralElementary

/-!
# The Relative `K₂`–`SK₁` Exact Sequence

For a commutative ring `R` and an ideal `I : Ideal R`, this module proves surjectivity and the
normal-closure kernel presentation of `St(R) →* St(R/I)`, identifies `ϕ_R(ker(St(R) →* St(R/I)))`
with `E(R, I)`, constructs the lift-independent connecting homomorphism
`PaperLib.Algebra.KTheory.RelativeSpecialK1.connectingHom : K₂(R/I) →* SK₁(R, I)` with ring
functoriality, and establishes multiplicative exactness of
`K₂(R) → K₂(R/I) → SK₁(R, I) → SK₁(R) → SK₁(R/I)` under standard Lean axioms.

## Main declarations

* `PaperLib.Algebra.KTheory.SteinbergGroup.map_surjective`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.ker_map_quotientMk_eq_normalClosure`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.map_ker_map_quotientMk_toStableGL`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_mem_relativeSL_of_map_eq`.
* `PaperLib.Algebra.KTheory.RelativeSpecialK1.connectingHom`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.connectingHom_apply_of_lift`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.map_connectingHom`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.exact_map_connectingHom`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.exact_connectingHom_toSpecialK1`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.exact_toSpecialK1_map`.

## References

* H. Bass, J. Milnor, and J.-P. Serre, *Solution of the congruence subgroup problem for
  $\mathrm{SL}_n$ ($n \ge 3$) and $\mathrm{Sp}_{2n}$ ($n \ge 2$)*, Publ. Math. IHÉS **33** (1967),
  59–137, DOI `10.1007/BF02684586`.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies **72**,
  Princeton University Press, 1971, ISBN `978-0-691-08101-4`, DOI `10.1515/9781400881796`, §§3–4.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013, ISBN `978-0-8218-9132-2`, Ch. III.
-/

public section
noncomputable section
open Matrix TauCeti
namespace PaperLib.Algebra.KTheory

private def slOfGLDetEqOne {R : Type*} [CommRing R] {n : ℕ} (u : GL (Fin n) R)
    (hu : Matrix.GeneralLinearGroup.det u = 1) : Matrix.SpecialLinearGroup (Fin n) R :=
  ⟨(u : Matrix (Fin n) (Fin n) R),
    by rw [← Matrix.GeneralLinearGroup.val_det_apply, hu, Units.val_one]⟩

private lemma toGL_slOfGLDetEqOne {R : Type*} [CommRing R] {n : ℕ} (u : GL (Fin n) R)
    (hu : Matrix.GeneralLinearGroup.det u = 1) : (slOfGLDetEqOne u hu).toGL = u := Units.ext rfl

/-! ## 4. The relative `K₂`–`SK₁` exact sequence -/

section ExactSequence
/-- A surjective ring homomorphism `f : R →+* S` induces a surjection `St(R) →* St(S)`. -/
theorem SteinbergGroup.map_surjective {R S : Type*} [Ring R] [Ring S] {f : R →+* S}
    (hf : Function.Surjective f) : Function.Surjective (SteinbergGroup.map f) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← IndexedSteinbergGroup.closure_range_gen,
    Subgroup.closure_le]
  rintro _ ⟨i, j, hij, s, rfl⟩; obtain ⟨r, rfl⟩ := hf s
  exact ⟨IndexedSteinbergGroup.gen hij r, SteinbergGroup.map_gen f hij r⟩

/-- The kernel of `PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I)` is the normal
closure in
`PaperLib.Algebra.KTheory.SteinbergGroup R` of `{gen hij a | i ≠ j, a ∈ I}`. -/
theorem SteinbergGroup.ker_map_quotientMk_eq_normalClosure (R : Type*) [CommRing R] (I : Ideal R) :
    (PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I)).ker =
      Subgroup.normalClosure {z : PaperLib.Algebra.KTheory.SteinbergGroup R |
        ∃ (i j : ℕ) (hij : i ≠ j) (a : R),
          a ∈ I ∧ PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij a = z} := by
  set S : Set (PaperLib.Algebra.KTheory.SteinbergGroup R) := {z | ∃ (i j : ℕ) (hij : i ≠ j) (a : R),
    a ∈ I ∧ PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij a = z}
  set N : Subgroup (PaperLib.Algebra.KTheory.SteinbergGroup R) := Subgroup.normalClosure S
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · let liftElem : R ⧸ I → R := Function.surjInv Ideal.Quotient.mk_surjective
    have hliftElem : ∀ q : R ⧸ I, Ideal.Quotient.mk I (liftElem q) = q :=
      Function.surjInv_eq Ideal.Quotient.mk_surjective
    let xGen : ∀ {i j : ℕ}, i ≠ j → R ⧸ I → PaperLib.Algebra.KTheory.SteinbergGroup R ⧸ N :=
      fun hij q ↦ QuotientGroup.mk' N (IndexedSteinbergGroup.gen hij (liftElem q))
    have hxGen_mk : ∀ {i j : ℕ} (hij : i ≠ j) (r : R),
        xGen hij (Ideal.Quotient.mk I r) =
          QuotientGroup.mk' N (IndexedSteinbergGroup.gen hij r) := fun hij r ↦ by
      apply eq_of_mul_inv_eq_one
      rw [← map_inv, ← map_mul, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_inv,
        IndexedSteinbergGroup.gen_mul_gen, ← sub_eq_add_neg, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure (s := S)
        ⟨_, _, hij, _, Ideal.Quotient.eq.mp (hliftElem (Ideal.Quotient.mk I r)), rfl⟩
    let σ : SteinbergGroup (R ⧸ I) →* SteinbergGroup R ⧸ N :=
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift xGen
        (fun hij q₁ q₂ ↦ by
          obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
          obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
          rw [← map_add, hxGen_mk, hxGen_mk, hxGen_mk, ← map_mul,
            PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen])
        (fun hij hkl hjk hil q₁ q₂ ↦ by
          obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
          obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
          rw [hxGen_mk, hxGen_mk]
          exact (IndexedSteinbergGroup.commute_gen hij hkl hjk hil r₁ r₂).map
            (QuotientGroup.mk' N))
        (fun hij hjk hik q₁ q₂ ↦ by
          obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
          obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
          rw [← map_mul, hxGen_mk, hxGen_mk, hxGen_mk, ← map_commutatorElement,
            PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen])
    have hcomp : σ.comp (PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I)) =
        QuotientGroup.mk' N := by
      ext i j hij r; rw [MonoidHom.comp_apply, PaperLib.Algebra.KTheory.SteinbergGroup.map_gen]
      exact (IndexedSteinbergGroup.lift_gen hij (Ideal.Quotient.mk I r)).trans
        (hxGen_mk hij r)
    intro w hw; rw [MonoidHom.mem_ker] at hw
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, ← DFunLike.congr_fun hcomp w,
      MonoidHom.comp_apply, hw, map_one]
  · rintro _ ⟨i, j, hij, a, ha, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, PaperLib.Algebra.KTheory.SteinbergGroup.map_gen,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, IndexedSteinbergGroup.gen_zero]

/-- The image of `ker(St(R) → St(R/I))` under `PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL
R` is
`StableGeneralLinearGroup.relativeElementarySubgroup R I`. -/
theorem SteinbergGroup.map_ker_map_quotientMk_toStableGL (R : Type*) [CommRing R] (I : Ideal R) :
    (PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I)).ker.map
        (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R) =
      StableGeneralLinearGroup.relativeElementarySubgroup R I := by
  rw [SteinbergGroup.ker_map_quotientMk_eq_normalClosure]
  set S : Set (PaperLib.Algebra.KTheory.SteinbergGroup R) := {z | ∃ (i j : ℕ) (hij : i ≠ j) (a : R),
    a ∈ I ∧ PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij a = z}
  set N : Subgroup (PaperLib.Algebra.KTheory.SteinbergGroup R) := Subgroup.normalClosure S
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    have : ((StableGeneralLinearGroup.relativeElementarySubgroup R I).comap
        (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R)).Normal :=
      ⟨fun z hz g ↦ by
        simp only [Subgroup.mem_comap, map_mul, map_inv] at hz ⊢
        exact StableGeneralLinearGroup.relativeElementarySubgroup_normal.conj_mem _ hz _⟩
    refine Subgroup.normalClosure_le_normal ?_; rintro _ ⟨i, j, hij, a, ha, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen]
    exact StableGeneralLinearGroup.of_mem_relativeElementarySubgroup
      (transvectionUnit_mem_relativeElementarySubgroup _ ha)
  · intro y hy
    obtain ⟨n, g, hg, rfl⟩ := StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff.mp hy
    refine Subgroup.map_le_iff_le_comap.mpr
      (relativeElementarySubgroup_le_iff.mpr fun e he i j hij {a} ha ↦ ?_) ⟨g, hg, rfl⟩
    obtain ⟨w, hw⟩ : TauCeti.StableGeneralLinearGroup.of R n e ∈
        (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).range :=
      PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL R ▸
        TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup he
    let z : PaperLib.Algebra.KTheory.SteinbergGroup R :=
      w * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (Fin.val_injective.ne hij) a * w⁻¹
    refine ⟨z, Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (s := S)
        ⟨i.val, j.val, Fin.val_injective.ne hij, a, ha, rfl⟩) w, ?_⟩
    simp only [z, map_mul, map_inv, hw,
      SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) a]

/-- Any lift `xLift : PaperLib.Algebra.KTheory.SteinbergGroup R` of `x :
PaperLib.Algebra.KTheory.AlgebraicK2 (R ⧸ I)` maps under
`toStableGL R` into `StableGeneralLinearGroup.relativeSL R I`. -/
theorem SteinbergGroup.toStableGL_mem_relativeSL_of_map_eq {R : Type*} [CommRing R] {I : Ideal R}
    {x : AlgebraicK2 (R ⧸ I)} {xLift : SteinbergGroup R}
    (hxLift : PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I) xLift = x.1) :
    SteinbergGroup.toStableGL R xLift ∈ StableGeneralLinearGroup.relativeSL R I := by
  rw [StableGeneralLinearGroup.relativeSL_def, Subgroup.mem_inf]; refine ⟨?_, ?_⟩
  · rw [MonoidHom.mem_ker, ← PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map, hxLift]
    exact MonoidHom.mem_ker.mp x.2
  · apply StableGeneralLinearGroup.elementarySubgroup_le_specialSubgroup R
    rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL]; exact ⟨xLift, rfl⟩

namespace RelativeSpecialK1
section ConnectingHom
variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}
private lemma mk_toStableGL_eq_of_lifts {x : PaperLib.Algebra.KTheory.AlgebraicK2 (R ⧸ I)}
    {xLift₁ xLift₂ : PaperLib.Algebra.KTheory.SteinbergGroup R}
    (hx₁ : PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I) xLift₁ = x.1)
    (hx₂ : PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I) xLift₂ = x.1) :
    RelativeSpecialK1.mk R I
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R xLift₁,
          SteinbergGroup.toStableGL_mem_relativeSL_of_map_eq hx₁⟩ =
      RelativeSpecialK1.mk R I
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R xLift₂,
          SteinbergGroup.toStableGL_mem_relativeSL_of_map_eq hx₂⟩ := by
  apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul, mk_eq_one_iff]
  change PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R xLift₁ *
      (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R xLift₂)⁻¹ ∈
    StableGeneralLinearGroup.relativeElementarySubgroup R I
  rw [← SteinbergGroup.map_ker_map_quotientMk_toStableGL, ← map_inv, ← map_mul]
  have hker : xLift₁ * xLift₂⁻¹ ∈ (SteinbergGroup.map (Ideal.Quotient.mk I)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hx₁, hx₂, mul_inv_cancel]
  exact ⟨xLift₁ * xLift₂⁻¹, hker, rfl⟩

variable (R I) in
/-- The **connecting homomorphism** `∂ : K₂(R/I) →* SK₁(R, I)` sending `x ∈ K₂(R/I)` to the class
in `RelativeSpecialK1 R I` of `toStableGL R xLift` for any lift `xLift ∈ St(R)` of `x`. -/
def connectingHom : PaperLib.Algebra.KTheory.AlgebraicK2 (R ⧸ I) →* RelativeSpecialK1 R I where
  toFun x :=
    let hsurj := SteinbergGroup.map_surjective (Ideal.Quotient.mk_surjective (I := I))
    RelativeSpecialK1.mk R I
      ⟨PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R (Function.surjInv hsurj x.1),
        SteinbergGroup.toStableGL_mem_relativeSL_of_map_eq (Function.surjInv_eq hsurj x.1)⟩
  map_one' := by
    let hsurj := SteinbergGroup.map_surjective (Ideal.Quotient.mk_surjective (I := I))
    refine (mk_toStableGL_eq_of_lifts
      (Function.surjInv_eq hsurj (1 : PaperLib.Algebra.KTheory.AlgebraicK2 (R ⧸ I)).1)
      (map_one (PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I)))).trans ?_
    rw [mk_eq_one_iff]; dsimp only; rw [map_one]; exact one_mem _
  map_mul' x y := by
    let hsurj := SteinbergGroup.map_surjective (Ideal.Quotient.mk_surjective (I := I))
    let xLift := Function.surjInv hsurj x.1
    let yLift := Function.surjInv hsurj y.1
    have hxy : SteinbergGroup.map (Ideal.Quotient.mk I) (xLift * yLift) = (x * y).1 := by
      rw [map_mul, Function.surjInv_eq hsurj x.1, Function.surjInv_eq hsurj y.1, Subgroup.coe_mul]
    refine (mk_toStableGL_eq_of_lifts (Function.surjInv_eq hsurj (x * y).1) hxy).trans ?_
    rw [← map_mul]; exact congrArg (RelativeSpecialK1.mk R I) (Subtype.ext (map_mul _ _ _))

/-- Explicit lift characterization of `RelativeSpecialK1.connectingHom`: for any
`xLift : PaperLib.Algebra.KTheory.SteinbergGroup R` lifting `x :
PaperLib.Algebra.KTheory.AlgebraicK2 (R ⧸ I)`,
`connectingHom R I x` is the quotient class of `⟨toStableGL R xLift, ...⟩`. -/
theorem connectingHom_apply_of_lift (x : PaperLib.Algebra.KTheory.AlgebraicK2 (R ⧸ I))
    {xLift : PaperLib.Algebra.KTheory.SteinbergGroup R}
    (hxLift : PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I) xLift = x.1) :
    RelativeSpecialK1.connectingHom R I x =
      RelativeSpecialK1.mk R I
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R xLift,
          SteinbergGroup.toStableGL_mem_relativeSL_of_map_eq hxLift⟩ :=
  mk_toStableGL_eq_of_lifts (Function.surjInv_eq
    (SteinbergGroup.map_surjective (Ideal.Quotient.mk_surjective (I := I))) x.1) hxLift

/-- Naturality of `RelativeSpecialK1.connectingHom` along `f : R →+* S` with `I.map f ≤ J`. -/
theorem map_connectingHom (f : R →+* S) (hIJ : I.map f ≤ J) (x : AlgebraicK2 (R ⧸ I)) :
    RelativeSpecialK1.map f hIJ (RelativeSpecialK1.connectingHom R I x) =
      RelativeSpecialK1.connectingHom S J
        (AlgebraicK2.map (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hIJ)) x) := by
  obtain ⟨xLift, hxLift⟩ :=
    SteinbergGroup.map_surjective (Ideal.Quotient.mk_surjective (I := I)) x.1
  let fbar : R ⧸ I →+* S ⧸ J := Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hIJ)
  have hfbar_lift : PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk J)
      (SteinbergGroup.map f xLift) = (AlgebraicK2.map fbar x).1 := by
    rw [AlgebraicK2.subtype_map, SteinbergGroup.map_map,
      ← Ideal.quotientMap_comp_mk (Ideal.map_le_iff_le_comap.mp hIJ),
      ← PaperLib.Algebra.KTheory.SteinbergGroup.map_map, hxLift]
  rw [connectingHom_apply_of_lift x hxLift, map_mk,
    connectingHom_apply_of_lift (PaperLib.Algebra.KTheory.AlgebraicK2.map fbar x) hfbar_lift]
  exact congrArg (RelativeSpecialK1.mk S J)
    (Subtype.ext (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map f xLift).symm)

variable (R I) in
/-- **Exactness at `K₂(R/I)`**: `K₂(R) → K₂(R/I) → SK₁(R, I)` is multiplicatively exact. -/
theorem exact_map_connectingHom :
    Function.MulExact (PaperLib.Algebra.KTheory.AlgebraicK2.map (Ideal.Quotient.mk I))
      (RelativeSpecialK1.connectingHom R I) := fun x ↦ by
  rw [Set.mem_range]; constructor
  · intro hx
    obtain ⟨xLift, hxLift⟩ :=
      SteinbergGroup.map_surjective (Ideal.Quotient.mk_surjective (I := I)) x.1
    rw [connectingHom_apply_of_lift x hxLift, mk_eq_one_iff] at hx; dsimp only at hx
    rw [← SteinbergGroup.map_ker_map_quotientMk_toStableGL] at hx
    obtain ⟨k, hk_ker, hk_eq⟩ := hx
    have hz_ker : xLift * k⁻¹ ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hk_eq, mul_inv_cancel]
    refine ⟨⟨xLift * k⁻¹, hz_ker⟩, Subtype.ext ?_⟩
    rw [PaperLib.Algebra.KTheory.AlgebraicK2.subtype_map, map_mul, map_inv, hxLift,
      MonoidHom.mem_ker.mp hk_ker, inv_one, mul_one]
  · rintro ⟨z, rfl⟩
    have hz_lift : PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I) z.1 =
        (PaperLib.Algebra.KTheory.AlgebraicK2.map (Ideal.Quotient.mk I) z).1 :=
      (PaperLib.Algebra.KTheory.AlgebraicK2.subtype_map (Ideal.Quotient.mk I) z).symm
    rw [connectingHom_apply_of_lift _ hz_lift, mk_eq_one_iff]; dsimp only
    rw [MonoidHom.mem_ker.mp z.2]; exact one_mem _

variable (R I) in
/-- **Exactness at `SK₁(R, I)`**: `K₂(R/I) → SK₁(R, I) → SK₁(R)` is multiplicatively exact. -/
theorem exact_connectingHom_toSpecialK1 :
    Function.MulExact (RelativeSpecialK1.connectingHom R I)
      (RelativeSpecialK1.toSpecialK1 R I) := fun y ↦ by
  rw [Set.mem_range]; constructor
  · intro hy
    obtain ⟨n, A, rfl⟩ := exists_mkSL y
    rw [toSpecialK1_mkSL, SpecialK1.mkSL_eq_one_iff] at hy
    obtain ⟨k, hnk, hk⟩ := hy
    have hs_elem : TauCeti.StableGeneralLinearGroup.of R n A.1.toGL ∈
        TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
      TauCeti.StableGeneralLinearGroup.of_stabilizeGL hnk A.1.toGL ▸
        TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup hk
    rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL] at hs_elem
    obtain ⟨xLift, hxLift⟩ := hs_elem
    have hx_ker : PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I) xLift ∈
        (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL (R ⧸ I)).ker := by
      rw [MonoidHom.mem_ker, PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map, hxLift]
      have hA_rel := StableGeneralLinearGroup.mem_relativeSL_iff.mpr ⟨n, A, rfl⟩
      exact StableGeneralLinearGroup.map_quotientMk_eq_one_of_mem_relativeSL hA_rel
    refine ⟨⟨PaperLib.Algebra.KTheory.SteinbergGroup.map (Ideal.Quotient.mk I) xLift, hx_ker⟩, ?_⟩
    rw [connectingHom_apply_of_lift _ rfl, mkSL_apply]
    exact congrArg (RelativeSpecialK1.mk R I) (Subtype.ext hxLift)
  · rintro ⟨x, hxy⟩
    obtain ⟨xLift, hxLift⟩ :=
      SteinbergGroup.map_surjective (Ideal.Quotient.mk_surjective (I := I)) x.1
    rw [← hxy, connectingHom_apply_of_lift x hxLift]
    obtain ⟨n, A, hA⟩ := StableGeneralLinearGroup.mem_relativeSL_iff.mp
      (SteinbergGroup.toStableGL_mem_relativeSL_of_map_eq hxLift)
    have hmk : RelativeSpecialK1.mk R I
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R xLift,
          SteinbergGroup.toStableGL_mem_relativeSL_of_map_eq hxLift⟩ =
        RelativeSpecialK1.mkSL n A := by
      rw [mkSL_apply]; exact congrArg (RelativeSpecialK1.mk R I) (Subtype.ext hA.symm)
    rw [hmk, toSpecialK1_mkSL, SpecialK1.mkSL_eq_one_iff]
    refine TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup_iff.mp ?_
    rw [hA, ← PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL]; exact ⟨xLift, rfl⟩

variable (R I) in
/-- **Exactness at `SK₁(R)`**: `SK₁(R, I) → SK₁(R) → SK₁(R/I)` is multiplicatively exact. -/
theorem exact_toSpecialK1_map :
    Function.MulExact (RelativeSpecialK1.toSpecialK1 R I)
      (SpecialK1.map (Ideal.Quotient.mk I)) := fun z ↦ by
  rw [Set.mem_range]; constructor
  · intro hz
    obtain ⟨n, A, rfl⟩ := SpecialK1.exists_mkSL z
    have hmk1 : TauCeti.AlgebraicK1.mk (R ⧸ I) n
        (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) A).toGL = 1 := by
      rw [← SpecialK1.coe_mkSL, ← SpecialK1.map_mkSL, hz, Subgroup.coe_one]
    obtain ⟨k, hnk, he_quot⟩ := TauCeti.AlgebraicK1.mk_eq_one_iff.mp hmk1
    let B : Matrix.SpecialLinearGroup (Fin k) R := stabilizeSL hnk A
    have hB_map : Units.map ((Ideal.Quotient.mk I).mapMatrix (m := Fin k)).toMonoidHom B.toGL ∈
        TauCeti.elementarySubgroup (Fin k) (R ⧸ I) := by
      have hstab : Units.map ((Ideal.Quotient.mk I).mapMatrix (m := Fin k)).toMonoidHom B.toGL =
          stabilizeGL (R ⧸ I) hnk
            (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) A).toGL := by
        rw [toGL_stabilizeSL, ← stabilizeGL_map]
        exact congrArg (stabilizeGL (R ⧸ I) hnk) (Units.ext rfl)
      rwa [hstab]
    obtain ⟨e, he_mem, he_eq⟩ :=
      exists_mem_elementarySubgroup_map_eq (Ideal.Quotient.mk_surjective (I := I)) hB_map
    have hd_e : Matrix.GeneralLinearGroup.det e = 1 :=
      (elementarySubgroup_le_iff (H := Matrix.GeneralLinearGroup.det.ker)).mpr
        (fun _ _ hij a ↦ det_transvectionUnit hij a) he_mem
    have hd_inv : Matrix.GeneralLinearGroup.det e⁻¹ = 1 := by rw [map_inv, hd_e, inv_one]
    let C : Matrix.SpecialLinearGroup (Fin k) R := B * slOfGLDetEqOne e⁻¹ hd_inv
    have hC_rel : C ∈ relativeSL k R I := by
      rw [mem_relativeSL_iff_map_eq_one]; apply Matrix.SpecialLinearGroup.toGL_injective
      have hmap : (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) C).toGL =
          Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) C.toGL := Units.ext rfl
      have he_eq' : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) e =
          Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) B.toGL := he_eq
      rw [hmap, map_mul, toGL_slOfGLDetEqOne, map_mul, map_inv, he_eq', mul_inv_cancel, map_one]
    refine ⟨RelativeSpecialK1.mkSL k ⟨C, hC_rel⟩, ?_⟩; rw [toSpecialK1_mkSL]; ext
    rw [SpecialK1.coe_mkSL, SpecialK1.coe_mkSL, map_mul, toGL_slOfGLDetEqOne, map_mul, map_inv]
    have he_k1 : TauCeti.AlgebraicK1.mk R k e = 1 :=
      TauCeti.AlgebraicK1.mk_eq_one_iff.mpr
        ⟨k, le_rfl, by rwa [stabilizeGL_refl, MonoidHom.id_apply]⟩
    rw [he_k1, inv_one, mul_one, toGL_stabilizeSL, TauCeti.AlgebraicK1.mk_stabilizeGL]
  · rintro ⟨y, rfl⟩
    obtain ⟨n, A, rfl⟩ := exists_mkSL y
    rw [toSpecialK1_mkSL, SpecialK1.map_mkSL, mem_relativeSL_iff_map_eq_one.mp A.2, map_one]

end ConnectingHom
end RelativeSpecialK1
end ExactSequence
end PaperLib.Algebra.KTheory
end
