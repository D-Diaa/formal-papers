module

public import PaperLib.RingTheory.Frobenius.HilbertKunz.Basic
public import PaperLib.RingTheory.Frobenius.HilbertKunz.FacetCone
public import PaperLib.RingTheory.Frobenius.HilbertKunz.LatticeCount
public import Mathlib.Algebra.MonoidAlgebra.Ideal

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hilbert–Kunz Multiplicity and $F$-Signature of Affine Monoid Algebras

This module proves **Eto's Hilbert–Kunz cone-complement volume theorem** (Eto 2002) and
**von Korff's $F$-signature polytope volume theorem** (von Korff 2012) for pointed, finitely
generated, saturated (normal) lattice submonoids `S : AddSubmonoid (Fin d → ℤ)` over **any** field
`k` of prime characteristic `p > 0` (`[Field k] [ExpChar k p]` with `1 < p`), without perfectness
or $F$-finiteness hypotheses on `k`.

For a pointed additive commutative monoid `M` (`[Subsingleton (AddUnits M)]`), the constant
coefficient projection
`PaperLib.AddMonoidAlgebra.constantCoeffAlgHom k M : k[M] →ₐ[k] k` (`f ↦ f.coeff 0`)
has kernel `PaperLib.AddMonoidAlgebra.irrelevantIdeal k M` (maximal when `k` is a field, finitely
generated when `AddMonoid.FG M`). Combining `FacetCone` with
`PaperLib.Ideal.length_quotient_eq_finrank_of_pow_ker_le` and `LatticeCount` identifies the
monomial complements of `Ideal.bracketPow (irrelevantIdeal k S) (p ^ e)` and
`PaperLib.Ideal.frobeniusSplittingIdeal (irrelevantIdeal k S) p e` with
`PaperLib.MeasureTheory.scaledLatticeSet (hilbertKunzPolytope S) (p ^ e)` and
`PaperLib.MeasureTheory.scaledLatticeSet (fSignaturePolytope S) (p ^ e)`.

## Main declarations

* `PaperLib.AddMonoidAlgebra.expChar_addMonoidAlgebra`,
  `PaperLib.AddMonoidAlgebra.constantCoeffAlgHom` (`_def`, `_apply`, `_single_zero`,
  `_single_of_ne`, `_surjective`), `PaperLib.AddMonoidAlgebra.irrelevantIdeal` (`_def`,
  `mem_irrelevantIdeal_iff`, `single_mem_irrelevantIdeal_iff`, `irrelevantIdeal_eq_span_nonzero`,
  `irrelevantIdeal_eq_span_of_closure_eq_top`, `fg_irrelevantIdeal_of_fg`,
  `isMaximal_irrelevantIdeal`).
* `PaperLib.AddMonoidAlgebra.quotientMonomialIdealEquiv`,
  `PaperLib.AddMonoidAlgebra.finrank_quotient_eq_ncard`.
* `PaperLib.AddMonoidAlgebra.mem_bracketPow_irrelevantIdeal_iff`,
  `PaperLib.AddMonoidAlgebra.finrank_quotient_bracketPow_irrelevantIdeal`,
  `PaperLib.AddMonoidAlgebra.mem_frobeniusSplittingIdeal_irrelevantIdeal_iff`,
  `PaperLib.AddMonoidAlgebra.finrank_quotient_frobeniusSplittingIdeal_irrelevantIdeal`.
* `PaperLib.AddMonoidAlgebra.hasHilbertKunzMultiplicity_irrelevantIdeal_volume_real`,
  `PaperLib.AddMonoidAlgebra.hilbertKunzMultiplicity_irrelevantIdeal_eq_volume_real`
  (**Eto's theorem**).
* `PaperLib.AddMonoidAlgebra.hasFSignature_irrelevantIdeal_volume_real`,
  `PaperLib.AddMonoidAlgebra.fSignature_irrelevantIdeal_eq_volume_real` (**von Korff's theorem**).
* Witnesses: `PaperLib.AddSubmonoid.nonnegOrthant` (`e_HK = s = 1`) and
  `PaperLib.AddSubmonoid.quadricCone` (`A₁`-singularity `k[x^2, xy, y^2]`,
  `s = 1/2 < 1 < 3/2 = e_HK`).
-/

public section

open Filter MeasureTheory Topology

namespace PaperLib

open PaperLib.MeasureTheory

namespace AddMonoidAlgebra

open _root_.AddMonoidAlgebra

/-! ### Constant-coefficient algebra hom, irrelevant ideal, and exponential characteristic -/

section IrrelevantIdeal

variable (k : Type*) [CommSemiring k] (M : Type*) [AddCommMonoid M]

/-- An additive monoid algebra inherits the exponential characteristic of its base semiring. -/
theorem expChar_addMonoidAlgebra (p : ℕ) [ExpChar k p] :
    ExpChar (AddMonoidAlgebra k M) p :=
  expChar_of_injective_algebraMap (fun _ _ h ↦ single_right_injective h) p

variable [Subsingleton (AddUnits M)]

private lemma add_eq_zero_iff_of_subsingleton {a b : M} :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, add_zero]⟩
  have ha : a = 0 := (AddCommMonoid.subsingleton_addUnits_iff M).mp inferInstance a b h
  exact ⟨ha, by simpa [ha] using h⟩

/-- The constant-coefficient `k`-algebra homomorphism `k[M] →ₐ[k] k`, sending `f ↦ f.coeff 0`.
Multiplicativity holds because `M` is pointed (`Subsingleton (AddUnits M)`). -/
@[expose] noncomputable def constantCoeffAlgHom : AddMonoidAlgebra k M →ₐ[k] k where
  toFun f := f.coeff 0
  map_one' := by simp [one_def]
  map_mul' f g := by
    classical
    rw [coeff_mul, Finsupp.sum]
    simp_rw [Finsupp.sum, add_eq_zero_iff_of_subsingleton]
    by_cases hf : (0 : M) ∈ f.coeff.support
    · rw [Finset.sum_eq_single (0 : M) (fun a _ ha0 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha0])
        (fun h ↦ absurd hf h)]
      by_cases hg : (0 : M) ∈ g.coeff.support
      · rw [Finset.sum_eq_single (0 : M) (fun b _ hb0 ↦ by simp [hb0]) (fun h ↦ absurd hg h)]; simp
      · rw [Finsupp.notMem_support_iff.mp hg, mul_zero]
        exact Finset.sum_eq_zero fun b hb ↦ by have hb0 : b ≠ 0 := fun h ↦ hg (h ▸ hb); simp [hb0]
    · rw [Finsupp.notMem_support_iff.mp hf, zero_mul]
      exact Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have ha0 : a ≠ 0 := fun h ↦ hf (h ▸ ha); simp [ha0]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp

/-- Definitional expansion of `PaperLib.AddMonoidAlgebra.constantCoeffAlgHom`. -/
theorem constantCoeffAlgHom_def (f : AddMonoidAlgebra k M) :
    constantCoeffAlgHom k M f = f.coeff 0 := rfl

@[simp, grind =]
theorem constantCoeffAlgHom_apply (f : AddMonoidAlgebra k M) :
    constantCoeffAlgHom k M f = f.coeff 0 := rfl

@[grind =]
theorem constantCoeffAlgHom_single_zero (c : k) :
    constantCoeffAlgHom k M (single (0 : M) c) = c := by
  classical rw [constantCoeffAlgHom_apply, coeff_single, Finsupp.single_eq_same]

@[grind =]
theorem constantCoeffAlgHom_single_of_ne {m : M} (hm : m ≠ 0) (c : k) :
    constantCoeffAlgHom k M (single m c) = 0 := by
  classical rw [constantCoeffAlgHom_apply, coeff_single, Finsupp.single_eq_of_ne hm.symm]

/-- `constantCoeffAlgHom k M` is surjective onto `k`. -/
theorem constantCoeffAlgHom_surjective : Function.Surjective (constantCoeffAlgHom k M) :=
  fun c ↦ ⟨single 0 c, constantCoeffAlgHom_single_zero k M c⟩

/-- The **irrelevant ideal** `𝔪 = ker (constantCoeffAlgHom k M)` of a pointed additive monoid
algebra `k[M]`, consisting of elements whose constant coefficient vanishes. -/
@[expose] noncomputable def irrelevantIdeal : Ideal (AddMonoidAlgebra k M) :=
  RingHom.ker (constantCoeffAlgHom k M).toRingHom

/-- Definitional expansion of `PaperLib.AddMonoidAlgebra.irrelevantIdeal`. -/
theorem irrelevantIdeal_def :
    irrelevantIdeal k M = RingHom.ker (constantCoeffAlgHom k M).toRingHom := rfl

@[simp, grind =]
theorem mem_irrelevantIdeal_iff {f : AddMonoidAlgebra k M} :
    f ∈ irrelevantIdeal k M ↔ f.coeff 0 = 0 := Iff.rfl

@[grind =]
theorem single_mem_irrelevantIdeal_iff {m : M} {c : k} :
    single m c ∈ irrelevantIdeal k M ↔ m ≠ 0 ∨ c = 0 := by
  classical
  rw [mem_irrelevantIdeal_iff, coeff_single, Finsupp.single_apply]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

/-- The irrelevant ideal of `k[M]` is generated by all non-unit monomials `{of' k M m | m ≠ 0}`. -/
theorem irrelevantIdeal_eq_span_nonzero :
    irrelevantIdeal k M = Ideal.span (of' k M '' {m : M | m ≠ 0}) := by
  ext f
  rw [mem_irrelevantIdeal_iff, mem_ideal_span_of'_image]
  refine ⟨fun hf0 m hm ↦ ⟨m, fun h0 ↦ (Finsupp.mem_support_iff.mp hm) (h0 ▸ hf0), 0,
      (zero_add m).symm⟩, fun h ↦ ?_⟩
  by_contra hf0
  obtain ⟨m', hm', d, hd⟩ := h 0 (Finsupp.mem_support_iff.mpr hf0)
  exact hm' ((add_eq_zero_iff_of_subsingleton M).mp hd.symm).2

/-- If `T : Set M` generates `M` and `0 ∉ T`, then `irrelevantIdeal k M` is generated by
`of' k M '' T`. -/
theorem irrelevantIdeal_eq_span_of_closure_eq_top {T : Set M}
    (hT : AddSubmonoid.closure T = ⊤) (h0 : (0 : M) ∉ T) :
    irrelevantIdeal k M = Ideal.span (of' k M '' T) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [mem_ideal_span_of'_image]
    intro m hm
    have hm0 : m ≠ 0 := fun h0' ↦ (Finsupp.mem_support_iff.mp hm) (h0' ▸ hf)
    refine (AddSubmonoid.closure_induction
      (motive := fun x _ ↦ x ≠ 0 → ∃ t ∈ T, ∃ d : M, x = d + t)
      (fun t ht _ ↦ ⟨t, ht, 0, (zero_add t).symm⟩) (fun h ↦ (h rfl).elim)
      (fun a b _ _ iha ihb hab ↦ by
        by_cases ha : a = 0
        · subst ha; simpa using ihb (by simpa using hab)
        · obtain ⟨t, ht, d, rfl⟩ := iha ha; exact ⟨t, ht, b + d, by abel⟩)
      (hT ▸ trivial)) hm0
  · rw [Ideal.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact (single_mem_irrelevantIdeal_iff k M).mpr (Or.inl fun h ↦ h0 (h ▸ ht))

/-- When `M` is finitely generated and pointed, `irrelevantIdeal k M` is a finitely generated ideal.
-/
theorem fg_irrelevantIdeal_of_fg [AddMonoid.FG M] : (irrelevantIdeal k M).FG := by
  classical
  obtain ⟨S₀, hS₀⟩ := AddMonoid.exists_of_isAddFG M
  let T : Finset M := S₀.erase 0
  have hTgen : AddSubmonoid.closure (T : Set M) = ⊤ := by
    rw [Finset.coe_erase, AddSubmonoid.closure_sdiff_singleton_zero, hS₀]
  refine ⟨T.image (of' k M), ?_⟩
  rw [Finset.coe_image]
  exact (irrelevantIdeal_eq_span_of_closure_eq_top k M hTgen (Finset.notMem_erase 0 S₀)).symm

end IrrelevantIdeal

/-- Over any field `k`, `irrelevantIdeal k M` is a maximal ideal of `k[M]`. -/
theorem isMaximal_irrelevantIdeal (k : Type*) [Field k] (M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] : (irrelevantIdeal k M).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (constantCoeffAlgHom k M).toRingHom
    (constantCoeffAlgHom_surjective k M)

/-! ### Monomial-ideal quotient linear equivalence and `finrank` -/

section MonomialQuotient

variable {k M : Type*} [CommRing k] [AddCommMonoid M]

/-- If an ideal `I` of `k[M]` is characterized by vanishing on a complement set `B : Set M`, then
`k[M] ⧸ I` is `k`-linearly equivalent to `B →₀ k`. -/
@[expose] noncomputable def quotientMonomialIdealEquiv (I : Ideal (AddMonoidAlgebra k M))
    (B : Set M) (hI : ∀ f : AddMonoidAlgebra k M, f ∈ I ↔ ∀ m ∈ B, f.coeff m = 0) :
    (AddMonoidAlgebra k M ⧸ I) ≃ₗ[k] (B →₀ k) := by
  classical
  let toLin : AddMonoidAlgebra k M →ₗ[k] (B →₀ k) :=
    { toFun := fun f ↦ Finsupp.comapDomain Subtype.val f.coeff Subtype.val_injective.injOn
      map_add' := fun _ _ ↦ by ext ⟨m, hm⟩; simp [Finsupp.comapDomain_apply]
      map_smul' := fun _ _ ↦ by ext ⟨m, hm⟩; simp [Finsupp.comapDomain_apply] }
  have hker : I.restrictScalars k ≤ LinearMap.ker toLin := fun f hf ↦ by
    rw [LinearMap.mem_ker]; ext ⟨m, hm⟩; exact (hI f).mp hf m hm
  let fwd := Submodule.liftQ (I.restrictScalars k) toLin hker
  let inv : (B →₀ k) →ₗ[k] (AddMonoidAlgebra k M ⧸ I) :=
    { toFun := fun g ↦ Ideal.Quotient.mk I (ofCoeff (g.mapDomain Subtype.val))
      map_add' := fun g₁ g₂ ↦ by change Ideal.Quotient.mk I _ = _; rw [Finsupp.mapDomain_add]; rfl
      map_smul' := fun c g ↦ by
        change Ideal.Quotient.mk I (ofCoeff ((c • g).mapDomain Subtype.val)) =
          c • Ideal.Quotient.mk I (ofCoeff (g.mapDomain Subtype.val))
        rw [Finsupp.mapDomain_smul]; rfl }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun g ↦ ?_) (LinearMap.ext fun q ↦ ?_)
  · ext b
    change (g.mapDomain Subtype.val) b.1 = g b
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective g b
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I (ofCoeff ((toLin f).mapDomain Subtype.val)) = Ideal.Quotient.mk I f
    rw [Ideal.Quotient.eq, hI]
    intro m hm
    change ((toLin f).mapDomain Subtype.val) (⟨m, hm⟩ : B).1 - f.coeff m = 0
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective (toLin f) ⟨m, hm⟩]
    simp [toLin, Finsupp.comapDomain_apply]

/-- Over a field `k`, if a monomial ideal `I` of `k[M]` is characterized by vanishing on a finite
set `B : Set M`, then `k[M] ⧸ I` is finite-dimensional over `k` of `finrank` equal to `B.ncard`. -/
theorem finrank_quotient_eq_ncard {F : Type*} [Field F] {I : Ideal (AddMonoidAlgebra F M)}
    {B : Set M} (hB : B.Finite)
    (hI : ∀ f : AddMonoidAlgebra F M, f ∈ I ↔ ∀ m ∈ B, f.coeff m = 0) :
    Module.Finite F (AddMonoidAlgebra F M ⧸ I) ∧
      Module.finrank F (AddMonoidAlgebra F M ⧸ I) = B.ncard := by
  have _ : Fintype B := hB.fintype
  let e : (AddMonoidAlgebra F M ⧸ I) ≃ₗ[F] (B → F) :=
    (quotientMonomialIdealEquiv I B hI).trans (Finsupp.linearEquivFunOnFinite F F B)
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

end MonomialQuotient

/-! ### Monomial characterizations of bracket powers and Frobenius splitting ideals -/

section MonomialHelpers

variable {d : ℕ} {S : AddSubmonoid (Fin d → ℤ)}

private lemma scaled_mem_realCone {u : Fin d → ℤ} (hu : u ∈ S) {q : ℕ} (hq : 0 < q) :
    (fun i ↦ (u i : ℝ) / (q : ℝ)) ∈ realCone S := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [show (fun i ↦ (u i : ℝ) / (q : ℝ)) = (q : ℝ)⁻¹ • (fun i ↦ (u i : ℝ)) by
    ext i; simp [div_eq_inv_mul]]
  exact (smul_mem_realCone_iff (inv_pos.mpr hqR)).mpr (intCast_mem_realCone hu)

private lemma mem_of_scaled_mem_realCone
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    {v : Fin d → ℤ} {q : ℕ} (hq : 0 < q)
    (hv : (fun i ↦ (v i : ℝ) / (q : ℝ)) ∈ realCone S) : v ∈ S := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine hSat v ?_
  rw [show (fun i ↦ (v i : ℝ)) = (q : ℝ) • (fun i ↦ (v i : ℝ) / (q : ℝ)) by
    ext i; simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hqR.ne']]
  exact (smul_mem_realCone_iff hqR).mpr hv

private lemma mem_scaled_fSignaturePolytope_iff
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    {q : ℕ} (hq : 0 < q) (u : S) :
    (u : Fin d → ℤ) ∈ scaledLatticeSet (fSignaturePolytope S) q ↔
      ∀ w : Fin d → ℤ, u.1 + (q : ℤ) • w ∈ S → w ∈ S := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hscale : ∀ w : Fin d → ℤ,
      (q : ℝ) • ((fun i ↦ (u.1 i : ℝ) / (q : ℝ)) + fun i ↦ (w i : ℝ)) =
        fun i ↦ ((u.1 + (q : ℤ) • w) i : ℝ) := fun w ↦ by
    ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
    rw [mul_div_cancel₀ _ hqR.ne']; push_cast; ring
  rw [mem_scaledLatticeSet_iff, mem_fSignaturePolytope_iff]
  refine ⟨fun h w hw ↦ h.2 w ((smul_mem_realCone_iff hqR).mp
      ((hscale w).symm ▸ intCast_mem_realCone hw)),
    fun h ↦ ⟨scaled_mem_realCone u.2 hq,
      fun w hw ↦ h w (hSat _ (hscale w ▸ (smul_mem_realCone_iff hqR).mpr hw))⟩⟩

private lemma span_bracketPow_pow_expChar {R : Type*} [CommSemiring R] {p : ℕ} [ExpChar R p]
    (s : Set R) (e : ℕ) :
    (Ideal.span s).bracketPow (p ^ e) = Ideal.span ((· ^ (p ^ e)) '' s) := by
  have heq : (Ideal.span s).bracketPow (p ^ e) = (Ideal.span s).map (iterateFrobenius R p e) := by
    rw [Ideal.bracketPow_def, Ideal.map]; congr 1
  rw [heq, Ideal.map_span]; congr 1

private lemma finrank_quotient_of_scaled_polytope {k : Type*} [Field k] {p : ℕ} [ExpChar k p]
    {P : Set (Fin d → ℝ)} (hB : Bornology.IsBounded P)
    (hPC : P ⊆ (realCone S : Set (Fin d → ℝ)))
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    {I : Ideal (AddMonoidAlgebra k S)} {e : ℕ}
    (hI : ∀ f : AddMonoidAlgebra k S, f ∈ I ↔
      ∀ u : S, (u : Fin d → ℤ) ∈ scaledLatticeSet P (p ^ e) → f.coeff u = 0) :
    Module.Finite k (AddMonoidAlgebra k S ⧸ I) ∧
      Module.finrank k (AddMonoidAlgebra k S ⧸ I) = (scaledLatticeSet P (p ^ e)).ncard := by
  have hqpos : 0 < p ^ e := expChar_pow_pos k p e
  let B : Set S := {u : S | (u : Fin d → ℤ) ∈ scaledLatticeSet P (p ^ e)}
  have hBimg : Subtype.val '' B = scaledLatticeSet P (p ^ e) := by
    ext v
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu,
      fun hv ↦ ⟨⟨v, mem_of_scaled_mem_realCone hSat hqpos (hPC hv)⟩, hv, rfl⟩⟩
  have hBfin : B.Finite :=
    (finite_scaledLatticeSet_of_isBounded hB hqpos).preimage Subtype.val_injective.injOn
  have hres := finrank_quotient_eq_ncard (F := k) (M := S) hBfin hI
  exact ⟨hres.1, hres.2.trans <| by
    rw [← hBimg, Set.ncard_image_of_injective _ Subtype.val_injective]⟩

private lemma exists_splitting_hom_of_mem_fSignature {k : Type*} [Field k] {p : ℕ} [ExpChar k p]
    {e : ℕ} {f : AddMonoidAlgebra k S} {u : S}
    (huP : ∀ w : Fin d → ℤ, u.1 + ((p ^ e : ℕ) : ℤ) • w ∈ S → w ∈ S)
    (hc : f.coeff u ≠ 0) :
    ∃ φ : AddMonoidAlgebra k S →+ AddMonoidAlgebra k S,
      (∀ a y : AddMonoidAlgebra k S, φ (a ^ (p ^ e) * y) = a * φ y) ∧ (φ f).coeff 0 = 1 := by
  classical
  have _ : ExpChar (AddMonoidAlgebra k S) p := expChar_addMonoidAlgebra k S p
  have hqpos : 0 < p ^ e := expChar_pow_pos k p e
  have hqZne : ((p ^ e : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hqpos.ne'
  obtain ⟨α, hα_lin, hα_one⟩ := Field.exists_addMonoidHom_frobenius_apply_one p e hc
  have huniq : ∀ {v w₁ w₂ : Fin d → ℤ},
      v = u.1 + ((p ^ e : ℕ) : ℤ) • w₁ → v = u.1 + ((p ^ e : ℕ) : ℤ) • w₂ → w₁ = w₂ :=
    fun h1 h2 ↦ funext fun i ↦ Int.eq_of_mul_eq_mul_left hqZne
      (congr_fun (add_left_cancel (h1.symm.trans h2)) i)
  let term : S → k → AddMonoidAlgebra k S := fun v c ↦
    if h : ∃ w : Fin d → ℤ, v.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w then
      single ⟨h.choose, huP h.choose (h.choose_spec ▸ v.2)⟩ (α c)
    else 0
  have hterm0 : ∀ v, term v 0 = 0 := fun v ↦ by dsimp only [term]; split_ifs <;> simp
  let φ : AddMonoidAlgebra k S →+ AddMonoidAlgebra k S :=
    ⟨⟨fun g ↦ g.coeff.sum term, by simp⟩, fun g₁ g₂ ↦
      Finsupp.sum_add_index' hterm0 fun v c₁ c₂ ↦ by
        dsimp only [term]; split_ifs <;> simp [map_add, single_add]⟩
  have hφ_single : ∀ v c, φ (single v c) = term v c := fun v c ↦
    Finsupp.sum_single_index (hterm0 v)
  refine ⟨φ, fun a ↦ ?_, ?_⟩
  · induction a using AddMonoidAlgebra.induction_linear with
    | zero => intro y; rw [zero_pow hqpos.ne', zero_mul, map_zero, zero_mul]
    | add a₁ a₂ ih₁ ih₂ =>
      intro y; rw [add_pow_expChar_pow a₁ a₂ p e, add_mul, map_add, ih₁ y, ih₂ y, add_mul]
    | single t r =>
      intro y
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
      | single v c =>
        rw [single_pow, single_mul_single, hφ_single, hφ_single]
        have hiff : (∃ w' : Fin d → ℤ, ((p ^ e) • t + v).1 = u.1 + ((p ^ e : ℕ) : ℤ) • w') ↔
            ∃ w : Fin d → ℤ, v.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w :=
          ⟨fun ⟨w', hw'⟩ ↦ ⟨w' - t.1, funext fun i ↦ by
              have hi : (p ^ e : ℕ) * t.1 i + v.1 i = u.1 i + (p ^ e : ℕ) * w' i :=
                congr_fun hw' i
              change v.1 i = u.1 i + (p ^ e : ℕ) * (w' i - t.1 i); linarith⟩,
            fun ⟨w, hw⟩ ↦ ⟨t.1 + w, funext fun i ↦ by
              have hi : v.1 i = u.1 i + (p ^ e : ℕ) * w i := congr_fun hw i
              change (p ^ e : ℕ) * t.1 i + v.1 i = u.1 i + (p ^ e : ℕ) * (t.1 i + w i); linarith⟩⟩
        by_cases hv : ∃ w : Fin d → ℤ, v.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w
        · have htv := hiff.mpr hv
          simp only [term, htv, hv, ↓reduceDIte, single_mul_single, hα_lin]
          congr 1; apply Subtype.ext; refine huniq htv.choose_spec (funext fun i ↦ ?_)
          have hi : v.1 i = u.1 i + (p ^ e : ℕ) * hv.choose i := congr_fun hv.choose_spec i
          change (p ^ e : ℕ) * t.1 i + v.1 i = u.1 i + (p ^ e : ℕ) * (t.1 i + hv.choose i)
          linarith
        · simp only [term, mt hiff.mp hv, hv, ↓reduceDIte, mul_zero]
  · change (f.coeff.sum term).coeff 0 = 1
    rw [Finsupp.sum, coeff_sum, show (∑ v ∈ f.coeff.support, (term v (f.coeff v)).coeff) 0 =
        ∑ v ∈ f.coeff.support, (term v (f.coeff v)).coeff 0 from
      map_sum (Finsupp.applyAddHom (0 : S)) _ _, Finset.sum_eq_single u]
    · have huex : ∃ w : Fin d → ℤ, u.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w := ⟨0, by simp⟩
      simp only [term, huex, ↓reduceDIte]
      have hsub : (⟨huex.choose, huP huex.choose (huex.choose_spec ▸ u.2)⟩ : S) = 0 :=
        Subtype.ext (huniq huex.choose_spec (by simp))
      rw [hsub, coeff_single, Finsupp.single_eq_same, hα_one]
    · intro v _ hvu; dsimp only [term]; split_ifs with hv
      · have hne : (⟨hv.choose, huP hv.choose (hv.choose_spec ▸ v.2)⟩ : S) ≠ 0 := fun h0 ↦ by
          have hch : hv.choose = 0 := congrArg Subtype.val h0
          exact hvu (Subtype.ext (by simpa [hch] using hv.choose_spec))
        rw [coeff_single, Finsupp.single_eq_of_ne hne.symm]
      · simp
    · intro h; exact absurd (Finsupp.mem_support_iff.mpr hc) h

end MonomialHelpers

section MonomialIdeals

variable {k : Type*} [Field k] {p d : ℕ} [ExpChar k p]
variable {S : AddSubmonoid (Fin d → ℤ)} [Subsingleton (AddUnits S)]

/-- Membership in `(irrelevantIdeal k S).bracketPow (p ^ e)` is equivalent to vanishing on the
scaled lattice set of `hilbertKunzPolytope S` at scale `p ^ e`. -/
theorem mem_bracketPow_irrelevantIdeal_iff
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (e : ℕ) (f : AddMonoidAlgebra k S) :
    f ∈ (irrelevantIdeal k S).bracketPow (p ^ e) ↔
      ∀ u : S, (u : Fin d → ℤ) ∈ scaledLatticeSet (hilbertKunzPolytope S) (p ^ e) →
        f.coeff u = 0 := by
  have _ : ExpChar (AddMonoidAlgebra k S) p := expChar_addMonoidAlgebra k S p
  have hqpos : 0 < p ^ e := expChar_pow_pos k p e
  have hqRpos : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.mpr hqpos
  have hbr : (irrelevantIdeal k S).bracketPow (p ^ e) =
      Ideal.span (of' k S '' ((fun m : S ↦ (p ^ e) • m) '' {m : S | m ≠ 0})) := by
    rw [irrelevantIdeal_eq_span_nonzero, span_bracketPow_pow_expChar (p := p),
      Set.image_image, Set.image_image]
    congr 1; exact Set.image_congr fun m _ ↦ by
      change (of' k S m) ^ (p ^ e) = of' k S ((p ^ e) • m)
      rw [of'_apply, of'_apply, single_pow, one_pow]
  rw [hbr, mem_ideal_span_of'_image]
  have hdiv : ∀ u : S,
      (∃ m' ∈ (fun m : S ↦ (p ^ e) • m) '' {m : S | m ≠ 0}, ∃ t : S, u = t + m') ↔
        (u : Fin d → ℤ) ∉ scaledLatticeSet (hilbertKunzPolytope S) (p ^ e) := fun u ↦ by
    have huC := scaled_mem_realCone u.2 hqpos
    simp only [mem_scaledLatticeSet_iff, mem_hilbertKunzPolytope_iff, huC, true_and,
      not_forall, not_not, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, t, hut⟩
      refine ⟨m.1, m.2, Subtype.coe_ne_coe.mpr hm, ?_⟩
      have hscale : ((p ^ e : ℕ) : ℝ) •
          ((fun i ↦ (u.1 i : ℝ) / ((p ^ e : ℕ) : ℝ)) - fun i ↦ (m.1 i : ℝ)) =
          fun i ↦ (t.1 i : ℝ) := by
        ext i
        have hu1 : u.1 i = t.1 i + (p ^ e : ℕ) * m.1 i := by
          simpa [nsmul_eq_mul] using congr_fun (congrArg Subtype.val hut) i
        change ((p ^ e : ℕ) : ℝ) * ((u.1 i : ℝ) / ((p ^ e : ℕ) : ℝ) - (m.1 i : ℝ)) = (t.1 i : ℝ)
        rw [mul_sub, mul_div_cancel₀ _ hqRpos.ne', hu1]; push_cast; ring
      exact (smul_mem_realCone_iff hqRpos).mp (hscale ▸ intCast_mem_realCone t.2)
    · rintro ⟨s, hs, hs0, hxs⟩
      have hscale : ((p ^ e : ℕ) : ℝ) •
          ((fun i ↦ (u.1 i : ℝ) / ((p ^ e : ℕ) : ℝ)) - fun i ↦ (s i : ℝ)) =
          fun i ↦ ((u.1 - (p ^ e : ℕ) • s) i : ℝ) := by
        ext i
        change ((p ^ e : ℕ) : ℝ) * ((u.1 i : ℝ) / ((p ^ e : ℕ) : ℝ) - (s i : ℝ)) =
          ((u.1 i - ((p ^ e : ℕ) : ℤ) * s i : ℤ) : ℝ)
        rw [mul_sub, mul_div_cancel₀ _ hqRpos.ne']; push_cast; ring
      refine ⟨(p ^ e) • ⟨s, hs⟩, ⟨⟨s, hs⟩, Subtype.coe_ne_coe.mp hs0, rfl⟩,
        ⟨u.1 - (p ^ e : ℕ) • s, hSat _ (hscale ▸ (smul_mem_realCone_iff hqRpos).mpr hxs)⟩,
        Subtype.ext ?_⟩
      change u.1 = (u.1 - (p ^ e : ℕ) • s) + (p ^ e : ℕ) • s; abel
  refine ⟨fun hf u hu ↦ by
      by_contra hnz; exact (hdiv u).mp (hf u (Finsupp.mem_support_iff.mpr hnz)) hu,
    fun hf u hu ↦ (hdiv u).mpr fun huin ↦ (Finsupp.mem_support_iff.mp hu) (hf u huin)⟩

/-- The `k`-dimension of `k[S] ⧸ (irrelevantIdeal k S).bracketPow (p ^ e)` equals the lattice-point
count `(scaledLatticeSet (hilbertKunzPolytope S) (p ^ e)).ncard`. -/
theorem finrank_quotient_bracketPow_irrelevantIdeal (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S) (e : ℕ) :
    Module.Finite k (AddMonoidAlgebra k S ⧸ (irrelevantIdeal k S).bracketPow (p ^ e)) ∧
      Module.finrank k (AddMonoidAlgebra k S ⧸ (irrelevantIdeal k S).bracketPow (p ^ e)) =
        (scaledLatticeSet (hilbertKunzPolytope S) (p ^ e)).ncard :=
  finrank_quotient_of_scaled_polytope (isBounded_hilbertKunzPolytope hFG) (fun _ hx ↦ hx.1) hSat
    (mem_bracketPow_irrelevantIdeal_iff (k := k) (p := p) hSat e)

private lemma length_quotient_eq_scaled_ncard (hFG : S.FG) {P : Set (Fin d → ℝ)}
    {I : Ideal (AddMonoidAlgebra k S)} (e : ℕ)
    (hle : (irrelevantIdeal k S).bracketPow (p ^ e) ≤ I)
    (hres : Module.Finite k (AddMonoidAlgebra k S ⧸ I) ∧
      Module.finrank k (AddMonoidAlgebra k S ⧸ I) = (scaledLatticeSet P (p ^ e)).ncard) :
    Module.length (AddMonoidAlgebra k S) (AddMonoidAlgebra k S ⧸ I) =
      ((scaledLatticeSet P (p ^ e)).ncard : ℕ∞) := by
  have _ : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr hFG
  have _ : Module.Finite k (AddMonoidAlgebra k S ⧸ I) := hres.1
  obtain ⟨N, -, hN⟩ := (fg_irrelevantIdeal_of_fg k S).exists_pow_le_bracketPow
    (expChar_pow_pos k p e).ne'
  rw [Ideal.length_quotient_eq_finrank_of_pow_ker_le (constantCoeffAlgHom k S) ⟨N, hN.trans hle⟩,
    hres.2]

/-- **Eto's Hilbert–Kunz cone-complement volume theorem** (existence form): for any pointed,
finitely generated, saturated lattice submonoid `S : AddSubmonoid (Fin d → ℤ)` and any field `k`
with `[ExpChar k p]` (`1 < p`), the irrelevant ideal of `k[S]` has Hilbert–Kunz multiplicity equal
to `volume.real (hilbertKunzPolytope S)`. -/
theorem hasHilbertKunzMultiplicity_irrelevantIdeal_volume_real (hp : 1 < p) (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S) :
    Ideal.HasHilbertKunzMultiplicity (irrelevantIdeal k S) p d
      (volume.real (hilbertKunzPolytope S)) := by
  have hlen : ∀ e, Module.length (AddMonoidAlgebra k S)
      (AddMonoidAlgebra k S ⧸ (irrelevantIdeal k S).bracketPow (p ^ e)) =
      ((scaledLatticeSet (hilbertKunzPolytope S) (p ^ e)).ncard : ℕ∞) := fun e ↦
    length_quotient_eq_scaled_ncard hFG e le_rfl
      (finrank_quotient_bracketPow_irrelevantIdeal (k := k) (p := p) hFG hSat e)
  refine ⟨fun e ↦ by rw [hlen e]; exact ENat.natCast_ne_top _, ?_⟩
  rw [show Ideal.hilbertKunzRatio (irrelevantIdeal k S) p d =
      fun e ↦ ((scaledLatticeSet (hilbertKunzPolytope S) (p ^ e)).ncard : ℝ) /
        ((p ^ e : ℕ) : ℝ) ^ d from funext fun e ↦ by
    rw [Ideal.hilbertKunzRatio_def, hlen e, ENat.toNat_natCast]]
  exact tendsto_ncard_scaledLatticeSet_pow_div_pow (isBounded_hilbertKunzPolytope hFG)
    (volume_frontier_hilbertKunzPolytope_eq_zero hFG) hp

/-- **Eto's Hilbert–Kunz cone-complement volume theorem** (value form):
`Ideal.hilbertKunzMultiplicity (irrelevantIdeal k S) p d = volume.real (hilbertKunzPolytope S)`.
-/
theorem hilbertKunzMultiplicity_irrelevantIdeal_eq_volume_real (hp : 1 < p) (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S) :
    Ideal.hilbertKunzMultiplicity (irrelevantIdeal k S) p d =
      volume.real (hilbertKunzPolytope S) :=
  (hasHilbertKunzMultiplicity_irrelevantIdeal_volume_real (k := k) hp hFG hSat)
    |>.hilbertKunzMultiplicity_eq

/-- Membership in `Ideal.frobeniusSplittingIdeal (irrelevantIdeal k S) p e` is equivalent to
vanishing on the scaled lattice set of `fSignaturePolytope S` at scale `p ^ e`. Works over
**any** field `k` (perfect or imperfect) with `[ExpChar k p]`. -/
theorem mem_frobeniusSplittingIdeal_irrelevantIdeal_iff
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S)
    (e : ℕ) (f : AddMonoidAlgebra k S) :
    f ∈ Ideal.frobeniusSplittingIdeal (irrelevantIdeal k S) p e ↔
      ∀ u : S, (u : Fin d → ℤ) ∈ scaledLatticeSet (fSignaturePolytope S) (p ^ e) →
        f.coeff u = 0 := by
  classical
  have hqpos : 0 < p ^ e := expChar_pow_pos k p e
  constructor
  · intro hf u hu; by_contra hc
    obtain ⟨φ, hφ_lin, hφ_one⟩ := exists_splitting_hom_of_mem_fSignature (k := k) (p := p)
      ((mem_scaled_fSignaturePolytope_iff hSat hqpos u).mp hu) hc
    exact one_ne_zero (hφ_one.symm.trans ((mem_irrelevantIdeal_iff k S).mp (hf φ hφ_lin)))
  · intro hf
    rw [← f.sum_coeff_single, Finsupp.sum]
    refine Ideal.sum_mem _ fun u hu ↦ ?_
    have hneg : ¬ ∀ w : Fin d → ℤ, u.1 + ((p ^ e : ℕ) : ℤ) • w ∈ S → w ∈ S :=
      mt (mem_scaled_fSignaturePolytope_iff hSat hqpos u).mpr fun hin ↦
        (Finsupp.mem_support_iff.mp hu) (hf u hin)
    push Not at hneg
    obtain ⟨w, huwS, hw_notS⟩ := hneg
    obtain ⟨s₀, hs₀, hws₀⟩ := hFull w
    let t₁ : S := ⟨w + s₀, hws₀⟩
    let t₀ : S := ⟨s₀, hs₀⟩
    let v : S := ⟨u.1 + ((p ^ e : ℕ) : ℤ) • w, huwS⟩
    have hsingle :
        single u (1 : k) ∈ Ideal.frobeniusSplittingIdeal (irrelevantIdeal k S) p e := by
      intro φ hφ; rw [mem_irrelevantIdeal_iff]
      have hid : (single t₁ (1 : k)) ^ (p ^ e) * single u 1 =
          (single t₀ (1 : k)) ^ (p ^ e) * single v 1 := by
        rw [single_pow, single_pow, one_pow, single_mul_single, single_mul_single, mul_one]
        congr 1; apply Subtype.ext; ext i
        change (p ^ e : ℕ) * (w i + s₀ i) + u.1 i = (p ^ e : ℕ) * s₀ i + (u.1 i + (p ^ e : ℕ) * w i)
        ring
      have hφeq : single t₁ (1 : k) * φ (single u 1) = single t₀ (1 : k) * φ (single v 1) := by
        rw [← hφ, ← hφ, hid]
      have hLHS : (single t₁ (1 : k) * φ (single u 1)).coeff t₁ = (φ (single u 1)).coeff 0 := by
        rw [coeff_single_mul_eq_mul_coeff (m₂ := 0) (H := fun m' _ ↦
          ⟨fun h ↦ add_left_cancel (h.trans (add_zero t₁).symm), fun h ↦ by simp [h]⟩), one_mul]
      have hRHS : (single t₀ (1 : k) * φ (single v 1)).coeff t₁ = 0 :=
        coeff_single_mul_of_forall_add_ne _ _ fun m' hm' ↦ hw_notS <| by
          have hm1 : s₀ + m'.1 = w + s₀ := congrArg Subtype.val hm'
          exact (add_right_cancel (by rw [add_comm, hm1] : m'.1 + s₀ = w + s₀)) ▸ m'.2
      exact hLHS.symm.trans ((congrArg (fun g ↦ g.coeff t₁) hφeq).trans hRHS)
    rw [show single u (f.coeff u) = algebraMap k (AddMonoidAlgebra k S) (f.coeff u) * single u 1 by
      simp]
    exact Ideal.mul_mem_left _ _ hsingle

/-- The `k`-dimension of `k[S] ⧸ Ideal.frobeniusSplittingIdeal (irrelevantIdeal k S) p e`
equals the lattice-point count `(scaledLatticeSet (fSignaturePolytope S) (p ^ e)).ncard`. -/
theorem finrank_quotient_frobeniusSplittingIdeal_irrelevantIdeal (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) (e : ℕ) :
    Module.Finite k
        (AddMonoidAlgebra k S ⧸ Ideal.frobeniusSplittingIdeal (irrelevantIdeal k S) p e) ∧
      Module.finrank k
          (AddMonoidAlgebra k S ⧸ Ideal.frobeniusSplittingIdeal (irrelevantIdeal k S) p e) =
        (scaledLatticeSet (fSignaturePolytope S) (p ^ e)).ncard :=
  finrank_quotient_of_scaled_polytope (isBounded_fSignaturePolytope hFG) (fun _ hx ↦ hx.1) hSat
    (mem_frobeniusSplittingIdeal_irrelevantIdeal_iff (k := k) (p := p) hSat hFull e)

/-- **von Korff's $F$-signature polytope volume theorem** (existence form): for any pointed,
finitely generated, saturated, full-rank lattice submonoid `S : AddSubmonoid (Fin d → ℤ)` and any
field `k` (perfect or imperfect) with `[ExpChar k p]` (`1 < p`), the irrelevant ideal of `k[S]`
has $F$-signature equal to `volume.real (fSignaturePolytope S)`. -/
theorem hasFSignature_irrelevantIdeal_volume_real (hp : 1 < p) (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) :
    Ring.HasFSignature p d (irrelevantIdeal k S) (volume.real (fSignaturePolytope S)) := by
  have hlen : ∀ e, Module.length (AddMonoidAlgebra k S)
      (AddMonoidAlgebra k S ⧸ Ideal.frobeniusSplittingIdeal (irrelevantIdeal k S) p e) =
      ((scaledLatticeSet (fSignaturePolytope S) (p ^ e)).ncard : ℕ∞) := fun e ↦
    length_quotient_eq_scaled_ncard hFG e
      (Ideal.bracketPow_le_frobeniusSplittingIdeal (irrelevantIdeal k S) p e)
      (finrank_quotient_frobeniusSplittingIdeal_irrelevantIdeal (k := k) (p := p) hFG hSat
        hFull e)
  refine ⟨fun e ↦ by rw [hlen e]; exact ENat.natCast_ne_top _, ?_⟩
  rw [show (fun e ↦ Ring.fSignatureRatio p d e (irrelevantIdeal k S)) =
      fun e ↦ ((scaledLatticeSet (fSignaturePolytope S) (p ^ e)).ncard : ℝ) /
        ((p ^ e : ℕ) : ℝ) ^ d from funext fun e ↦ by
    rw [Ring.fSignatureRatio_def, hlen e, ENat.toNat_natCast]]
  exact tendsto_ncard_scaledLatticeSet_pow_div_pow (isBounded_fSignaturePolytope hFG)
    (volume_frontier_fSignaturePolytope_eq_zero hFG hSat hFull) hp

/-- **von Korff's $F$-signature polytope volume theorem** (value form):
`Ring.fSignature p d (irrelevantIdeal k S) = volume.real (fSignaturePolytope S)`. -/
theorem fSignature_irrelevantIdeal_eq_volume_real (hp : 1 < p) (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) :
    Ring.fSignature p d (irrelevantIdeal k S) = volume.real (fSignaturePolytope S) :=
  (hasFSignature_irrelevantIdeal_volume_real (k := k) hp hFG hSat hFull).fSignature_eq

end MonomialIdeals

end AddMonoidAlgebra

/-! ### Nontrivial witnesses: nonnegative orthant and the $A_1$-singularity quadric cone -/

namespace AddSubmonoid

/-- The nonnegative integer orthant `{u : Fin d → ℤ | ∀ i, 0 ≤ u i}`. -/
@[expose] def nonnegOrthant (d : ℕ) : AddSubmonoid (Fin d → ℤ) where
  carrier := {u : Fin d → ℤ | ∀ i, 0 ≤ u i}
  zero_mem' _ := le_rfl
  add_mem' ha hb i := add_nonneg (ha i) (hb i)

/-- Definitional expansion of `PaperLib.AddSubmonoid.nonnegOrthant`. -/
theorem nonnegOrthant_def (d : ℕ) :
    (nonnegOrthant d : Set (Fin d → ℤ)) = {u : Fin d → ℤ | ∀ i, 0 ≤ u i} := rfl

@[grind =]
theorem mem_nonnegOrthant_iff {d : ℕ} {u : Fin d → ℤ} :
    u ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ u i := Iff.rfl

instance instSubsingletonAddUnitsNonnegOrthant (d : ℕ) :
    Subsingleton (AddUnits (nonnegOrthant d)) :=
  (AddCommMonoid.subsingleton_addUnits_iff _).mpr fun x y hxy ↦ Subtype.ext <| funext fun i ↦ by
    have hx := x.2 i; have hy := y.2 i
    have h : x.1 i + y.1 i = 0 := congr_fun (congrArg Subtype.val hxy) i
    change x.1 i = 0; omega

/-- `PaperLib.AddSubmonoid.nonnegOrthant d` is finitely generated (by the standard basis vectors).
-/
theorem fg_nonnegOrthant (d : ℕ) : (nonnegOrthant d).FG := by
  classical
  refine AddSubmonoid.isAddFG_iff.mpr
    ⟨Finset.univ.image (fun i : Fin d ↦ Pi.single i (1 : ℤ)), le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨i, rfl⟩ j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  · intro u hu
    have hsum : u = ∑ i : Fin d, (u i).toNat • Pi.single i (1 : ℤ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Int.toNat_of_nonneg (hu j)]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    exact AddSubmonoid.sum_mem _ fun i _ ↦ AddSubmonoid.nsmul_mem _
      (AddSubmonoid.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) _

/-- `PaperLib.AddSubmonoid.nonnegOrthant d` is full-rank in `Fin d → ℤ`. -/
theorem full_nonnegOrthant (d : ℕ) (w : Fin d → ℤ) :
    ∃ s ∈ nonnegOrthant d, w + s ∈ nonnegOrthant d :=
  ⟨fun i ↦ |w i|, fun i ↦ abs_nonneg _, fun i ↦ by
    change 0 ≤ w i + |w i|; linarith [neg_abs_le (w i)]⟩

/-- The $A_1$-singularity (2nd Veronese) lattice cone
`{(a, b) ∈ ℤ² | 0 ≤ b ∧ b ≤ 2 * a}` in `Fin 2 → ℤ`, whose monoid algebra is `k[x^2, xy, y^2]`. -/
@[expose] def quadricCone : AddSubmonoid (Fin 2 → ℤ) where
  carrier := {u : Fin 2 → ℤ | 0 ≤ u 1 ∧ u 1 ≤ 2 * u 0}
  zero_mem' := ⟨le_rfl, by simp⟩
  add_mem' {a b} ha hb := ⟨add_nonneg ha.1 hb.1, by
    change a 1 + b 1 ≤ 2 * (a 0 + b 0); linarith [ha.2, hb.2]⟩

/-- Definitional expansion of `PaperLib.AddSubmonoid.quadricCone`. -/
theorem quadricCone_def :
    (quadricCone : Set (Fin 2 → ℤ)) = {u : Fin 2 → ℤ | 0 ≤ u 1 ∧ u 1 ≤ 2 * u 0} := rfl

@[simp, grind =]
theorem mem_quadricCone_iff {u : Fin 2 → ℤ} :
    u ∈ quadricCone ↔ 0 ≤ u 1 ∧ u 1 ≤ 2 * u 0 := Iff.rfl

instance instSubsingletonAddUnitsQuadricCone : Subsingleton (AddUnits quadricCone) :=
  (AddCommMonoid.subsingleton_addUnits_iff _).mpr fun x y hxy ↦ Subtype.ext <| funext fun i ↦ by
    obtain ⟨hx1, hx2⟩ := x.2; obtain ⟨hy1, hy2⟩ := y.2
    have h0 : x.1 0 + y.1 0 = 0 := congr_fun (congrArg Subtype.val hxy) 0
    have h1 : x.1 1 + y.1 1 = 0 := congr_fun (congrArg Subtype.val hxy) 1
    fin_cases i
    · change x.1 0 = 0; omega
    · change x.1 1 = 0; omega

/-- `PaperLib.AddSubmonoid.quadricCone` is finitely generated (by `(1, 0), (1, 1), (1, 2)`). -/
theorem fg_quadricCone : quadricCone.FG := by
  classical
  let e₀ : Fin 2 → ℤ := ![1, 0]; let e₁ : Fin 2 → ℤ := ![1, 1]; let e₂ : Fin 2 → ℤ := ![1, 2]
  refine AddSubmonoid.isAddFG_iff.mpr ⟨{e₀, e₁, e₂}, le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    rintro u (rfl | rfl | rfl) <;> simp [e₀, e₁, e₂]
  · intro u ⟨hu1, hu2⟩
    let k : ℕ := (u 1).toNat / 2; let r : ℕ := (u 1).toNat % 2; let a : ℕ := (u 0).toNat - k - r
    rw [show u = a • e₀ + r • e₁ + k • e₂ by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂, a, k, r] <;> omega]
    exact add_mem (add_mem (nsmul_mem (AddSubmonoid.subset_closure (by simp)) a)
      (nsmul_mem (AddSubmonoid.subset_closure (by simp)) r))
      (nsmul_mem (AddSubmonoid.subset_closure (by simp)) k)

/-- `PaperLib.AddSubmonoid.quadricCone` is full-rank in `Fin 2 → ℤ`. -/
theorem full_quadricCone (w : Fin 2 → ℤ) :
    ∃ s ∈ quadricCone, w + s ∈ quadricCone :=
  ⟨![|w 0| + 2 * |w 1|, |w 1|], ⟨abs_nonneg _, by
      change |w 1| ≤ 2 * (|w 0| + 2 * |w 1|); linarith [abs_nonneg (w 0), abs_nonneg (w 1)]⟩,
    ⟨by change 0 ≤ w 1 + |w 1|; linarith [neg_abs_le (w 1)], by
      change w 1 + |w 1| ≤ 2 * (w 0 + (|w 0| + 2 * |w 1|))
      linarith [neg_abs_le (w 0), le_abs_self (w 1), abs_nonneg (w 1)]⟩⟩

end AddSubmonoid

namespace AddMonoidAlgebra

section Witnesses

private theorem realCone_nonnegOrthant (d : ℕ) (x : Fin d → ℝ) :
    x ∈ realCone (AddSubmonoid.nonnegOrthant d) ↔ ∀ i, 0 ≤ x i := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hle : realCone (AddSubmonoid.nonnegOrthant d) ≤
        { carrier := {y : Fin d → ℝ | ∀ i, 0 ≤ y i}
          add_mem' := fun ha hb i ↦ add_nonneg (ha i) (hb i)
          zero_mem' := fun _ ↦ le_rfl
          smul_mem' := fun c _ hy i ↦ mul_nonneg c.2 (hy i) } := by
      rw [realCone_def, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩ i; change (0 : ℝ) ≤ (u i : ℝ); exact_mod_cast hu i
    exact hle hx
  · rw [show x = ∑ i : Fin d, x i • (fun j : Fin d ↦ ((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℝ)) by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem (realCone _) ⟨x i, hx i⟩
      (intCast_mem_realCone fun j ↦ by by_cases hji : j = i <;> simp [hji])

/-- `hilbertKunzPolytope (nonnegOrthant d)` equals the half-open unit cube `[0, 1)^d`. -/
theorem hilbertKunzPolytope_nonnegOrthant (d : ℕ) :
    hilbertKunzPolytope (AddSubmonoid.nonnegOrthant d) =
      Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [mem_hilbertKunzPolytope_iff, realCone_nonnegOrthant, Set.mem_univ_pi, Set.mem_Ico]
  refine ⟨fun ⟨hx0, hsub⟩ i ↦ ⟨hx0 i, by
      by_contra hge; push Not at hge
      refine hsub (Pi.single i (1 : ℤ))
        (fun j ↦ by by_cases h : j = i <;> simp [h])
        (by intro h0; simpa using congr_fun h0 i) fun j ↦ ?_
      by_cases hji : j = i
      · subst hji; simpa using sub_nonneg.mpr hge
      · simp [Pi.single_eq_of_ne hji, hx0 j]⟩,
    fun hx ↦ ⟨fun i ↦ (hx i).1, fun s hs hs0 hdiff ↦ ?_⟩⟩
  have hex : ∃ i : Fin d, 1 ≤ s i := by
    by_contra! hall
    exact hs0 (funext fun i ↦ by have := hs i; have := hall i; change s i = 0; omega)
  obtain ⟨i, hi⟩ := hex
  have h1 : (0 : ℝ) ≤ x i - (s i : ℝ) := hdiff i
  have h2 : (1 : ℝ) ≤ (s i : ℝ) := by exact_mod_cast hi
  linarith [(hx i).2]

/-- `fSignaturePolytope (nonnegOrthant d)` equals the half-open unit cube `[0, 1)^d`. -/
theorem fSignaturePolytope_nonnegOrthant (d : ℕ) :
    fSignaturePolytope (AddSubmonoid.nonnegOrthant d) =
      Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1 := by
  refine Set.Subset.antisymm
    (by rw [← hilbertKunzPolytope_nonnegOrthant d]
        exact fSignaturePolytope_subset_hilbertKunzPolytope)
    fun x hx ↦ ?_
  rw [mem_fSignaturePolytope_iff, realCone_nonnegOrthant]
  refine ⟨fun i ↦ (hx i (Set.mem_univ i)).1, fun w hw i ↦ ?_⟩
  have h1 : 0 ≤ x i + (w i : ℝ) := (realCone_nonnegOrthant d _).mp hw i
  have h2 : x i < 1 := (hx i (Set.mem_univ i)).2
  have hlt : (-1 : ℤ) < w i := by exact_mod_cast show (-1 : ℝ) < (w i : ℝ) by linarith
  omega

/-- Positive witness: `k[ℕ^d]` has Hilbert–Kunz multiplicity `1` at dimension `d` over any field
`k` of characteristic `p > 0`. -/
theorem hasHilbertKunzMultiplicity_nonnegOrthant {k : Type*} [Field k] {p : ℕ} [ExpChar k p]
    (hp : 1 < p) (d : ℕ) :
    Ideal.HasHilbertKunzMultiplicity (irrelevantIdeal k (AddSubmonoid.nonnegOrthant d)) p d 1 := by
  have h := hasHilbertKunzMultiplicity_irrelevantIdeal_volume_real (k := k) hp
    (AddSubmonoid.fg_nonnegOrthant d)
    (fun u hu i ↦ by exact_mod_cast (realCone_nonnegOrthant d _).mp hu i)
  rwa [hilbertKunzPolytope_nonnegOrthant d, volume_real_pi_Ico_zero_one d] at h

/-- Positive witness: `k[ℕ^d]` has $F$-signature `1` at dimension `d` over any field `k`
(perfect or imperfect) of characteristic `p > 0`. -/
theorem hasFSignature_nonnegOrthant {k : Type*} [Field k] {p : ℕ} [ExpChar k p]
    (hp : 1 < p) (d : ℕ) :
    Ring.HasFSignature p d (irrelevantIdeal k (AddSubmonoid.nonnegOrthant d)) 1 := by
  have h := hasFSignature_irrelevantIdeal_volume_real (k := k) hp
    (AddSubmonoid.fg_nonnegOrthant d)
    (fun u hu i ↦ by exact_mod_cast (realCone_nonnegOrthant d _).mp hu i)
    (AddSubmonoid.full_nonnegOrthant d)
  rwa [fSignaturePolytope_nonnegOrthant d, volume_real_pi_Ico_zero_one d] at h

private theorem realCone_quadricCone (x : Fin 2 → ℝ) :
    x ∈ realCone AddSubmonoid.quadricCone ↔ 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hle : realCone AddSubmonoid.quadricCone ≤
        { carrier := {y : Fin 2 → ℝ | 0 ≤ y 1 ∧ y 1 ≤ 2 * y 0}
          add_mem' := fun {a b} ha hb ↦
            ⟨add_nonneg ha.1 hb.1, by change a 1 + b 1 ≤ 2 * (a 0 + b 0); linarith [ha.2, hb.2]⟩
          zero_mem' := ⟨le_rfl, by simp⟩
          smul_mem' := fun c _ hy ↦ ⟨mul_nonneg c.2 hy.1, by
            change (c : ℝ) * _ ≤ 2 * ((c : ℝ) * _); nlinarith [c.2, hy.2]⟩ } := by
      rw [realCone_def, Submodule.span_le]
      rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      change (0 : ℝ) ≤ (u 1 : ℝ) ∧ (u 1 : ℝ) ≤ 2 * (u 0 : ℝ)
      exact ⟨by exact_mod_cast hu1, by exact_mod_cast hu2⟩
    exact hle hx
  · rw [show x = (x 0 - x 1 / 2) • (fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ)) +
        (x 1 / 2) • (fun i : Fin 2 ↦ ((![1, 2] : Fin 2 → ℤ) i : ℝ)) by
      ext i; fin_cases i <;> simp]
    exact (realCone _).add_mem
      (Submodule.smul_mem (realCone _) ⟨x 0 - x 1 / 2, by linarith⟩
        (intCast_mem_realCone (by simp [AddSubmonoid.quadricCone])))
      (Submodule.smul_mem (realCone _) ⟨x 1 / 2, by linarith⟩
        (intCast_mem_realCone (by simp [AddSubmonoid.quadricCone])))

private lemma quadricCone_sat (u : Fin 2 → ℤ)
    (hu : (fun i ↦ (u i : ℝ)) ∈ realCone AddSubmonoid.quadricCone) :
    u ∈ AddSubmonoid.quadricCone := by
  obtain ⟨h1, h2⟩ := (realCone_quadricCone _).mp hu
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private def quadricMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 2 else -1)

private noncomputable def quadricMatInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (1 / 2 : ℝ) else if j = 0 then 1 else 0

private noncomputable def quadricCoordEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' quadricMat) (Matrix.toLin' quadricMatInv)
    (by ext j i; fin_cases j <;> fin_cases i <;>
          simp [quadricMat, quadricMatInv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two])
    (by ext j i; fin_cases j <;> fin_cases i <;>
          simp [quadricMat, quadricMatInv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two])

private theorem det_quadricCoordEquiv_symm :
    |LinearMap.det (quadricCoordEquiv.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))| = 1 / 2 := by
  have hdet :
      LinearMap.det (quadricCoordEquiv.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = -(1 / 2) := by
    change LinearMap.det (Matrix.toLin' quadricMatInv) = -(1 / 2)
    rw [LinearMap.det_toLin', Matrix.det_fin_two]; simp [quadricMatInv]
  rw [hdet, abs_neg, abs_of_pos (by norm_num)]

private theorem quadricCoordEquiv_apply (x : Fin 2 → ℝ) :
    quadricCoordEquiv x 0 = x 1 ∧ quadricCoordEquiv x 1 = 2 * x 0 - x 1 := by
  constructor <;> simp [quadricCoordEquiv, quadricMat, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

/-- Exact volume of the $F$-signature polytope of the $A_1$-singularity cone `quadricCone`:
`volume.real (fSignaturePolytope quadricCone) = 1 / 2`. -/
theorem volume_real_fSignaturePolytope_quadricCone :
    volume.real (fSignaturePolytope AddSubmonoid.quadricCone) = 1 / 2 := by
  let Q : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1
  have hpre : fSignaturePolytope AddSubmonoid.quadricCone = quadricCoordEquiv ⁻¹' Q := by
    ext x; obtain ⟨h0, h1⟩ := quadricCoordEquiv_apply x
    simp only [mem_fSignaturePolytope_iff, realCone_quadricCone, Set.mem_preimage, Q,
      Set.mem_univ_pi, Set.mem_Ico, Fin.forall_fin_two, h0, h1]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hw⟩
      refine ⟨⟨hx1, ?_⟩, ⟨by linarith, ?_⟩⟩
      · by_contra hge; push Not at hge
        have : (![0, -1] : Fin 2 → ℤ) ∈ AddSubmonoid.quadricCone :=
          hw ![0, -1] (by simp; constructor <;> linarith)
        simp at this
      · by_contra hge; push Not at hge
        have : (![0, 1] : Fin 2 → ℤ) ∈ AddSubmonoid.quadricCone :=
          hw ![0, 1] (by simp; constructor <;> linarith)
        simp at this
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
      refine ⟨⟨h0a, by linarith⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
      have hw1' : 0 ≤ x 1 + (w 1 : ℝ) := hw1
      have hw2' : x 1 + (w 1 : ℝ) ≤ 2 * (x 0 + (w 0 : ℝ)) := hw2
      have hi1 : (-1 : ℤ) < w 1 := by exact_mod_cast show (-1 : ℝ) < (w 1 : ℝ) by linarith
      have hi2 : (-1 : ℤ) < 2 * w 0 - w 1 := by
        exact_mod_cast show (-1 : ℝ) < (2 * (w 0 : ℝ) - (w 1 : ℝ)) by linarith
      exact ⟨by omega, by omega⟩
  rw [hpre, Measure.real, Measure.addHaar_preimage_linearEquiv, det_quadricCoordEquiv_symm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← Measure.real,
    volume_real_pi_Ico_zero_one 2, mul_one]

private lemma quadricCone_fst_pos {s : Fin 2 → ℤ} (hs : s ∈ AddSubmonoid.quadricCone)
    (hs0 : s ≠ 0) : 1 ≤ s 0 := by
  by_contra h; push Not at h; apply hs0; ext i
  obtain ⟨hs1, hs2⟩ := hs
  fin_cases i
  · change s 0 = 0; omega
  · change s 1 = 0; omega

private lemma quadricCone_not_sub_mem {x : Fin 2 → ℝ} {a b : ℤ} (hab : a + b ≤ 3)
    (h1 : x 1 < (a : ℝ)) (h2 : 2 * x 0 - x 1 < (b : ℝ))
    {s : Fin 2 → ℤ} (hs : s ∈ AddSubmonoid.quadricCone) (hs0 : s ≠ 0)
    (hd1 : 0 ≤ (x - fun i ↦ (s i : ℝ)) 1)
    (hd2 : (x - fun i ↦ (s i : ℝ)) 1 ≤ 2 * (x - fun i ↦ (s i : ℝ)) 0) : False := by
  have hpos := quadricCone_fst_pos hs hs0
  have hd1' : 0 ≤ x 1 - (s 1 : ℝ) := hd1
  have hd2' : x 1 - (s 1 : ℝ) ≤ 2 * (x 0 - (s 0 : ℝ)) := hd2
  have hu : s 1 < a := by exact_mod_cast show (s 1 : ℝ) < (a : ℝ) by linarith
  have hv : 2 * s 0 - s 1 < b := by
    exact_mod_cast show (2 * (s 0 : ℝ) - (s 1 : ℝ)) < (b : ℝ) by linarith
  obtain ⟨hs1, hs2⟩ := hs; omega

/-- Exact volume of the Hilbert–Kunz polytope of the $A_1$-singularity cone `quadricCone`:
`volume.real (hilbertKunzPolytope quadricCone) = 3 / 2`. -/
theorem volume_real_hilbertKunzPolytope_quadricCone :
    volume.real (hilbertKunzPolytope AddSubmonoid.quadricCone) = 3 / 2 := by
  let R₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ico (0 : ℝ) 1, Set.Ico (0 : ℝ) 2]
  let R₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ico (1 : ℝ) 2, Set.Ico (0 : ℝ) 1]
  have hpre : hilbertKunzPolytope AddSubmonoid.quadricCone = quadricCoordEquiv ⁻¹' (R₁ ∪ R₂) := by
    ext x; obtain ⟨h0, h1⟩ := quadricCoordEquiv_apply x
    simp only [mem_hilbertKunzPolytope_iff, realCone_quadricCone, Set.mem_preimage,
      Set.mem_union, R₁, R₂, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Ico,
      Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hsub⟩
      have hn0 : 2 * x 0 - x 1 < 2 := by
        by_contra hge; push Not at hge
        exact hsub ![1, 0] (by simp) (by intro h; simpa using congr_fun h 0)
          (by simp; constructor <;> linarith)
      have hn2 : x 1 < 2 := by
        by_contra hge; push Not at hge
        exact hsub ![1, 2] (by simp) (by intro h; simpa using congr_fun h 0)
          (by simp; constructor <;> linarith)
      have hn1 : x 1 < 1 ∨ 2 * x 0 - x 1 < 1 := by
        by_contra h; push Not at h
        exact hsub ![1, 1] (by simp) (by intro h'; simpa using congr_fun h' 0)
          (by simp; constructor <;> linarith)
      rcases lt_or_ge (x 1) 1 with hxa | hxa
      · exact Or.inl ⟨⟨hx1, hxa⟩, ⟨by linarith, hn0⟩⟩
      · exact Or.inr ⟨⟨hxa, hn2⟩, ⟨by linarith, hn1.resolve_left (not_lt.mpr hxa)⟩⟩
    · rintro (⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ | ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩)
      · exact ⟨⟨h0a, by linarith⟩, fun s hs hs0 ⟨hd1, hd2⟩ ↦
          quadricCone_not_sub_mem (a := 1) (b := 2) (by omega) (by norm_cast) (by norm_cast)
            hs hs0 hd1 hd2⟩
      · exact ⟨⟨by linarith, by linarith⟩, fun s hs hs0 ⟨hd1, hd2⟩ ↦
          quadricCone_not_sub_mem (a := 2) (b := 1) (by omega) (by norm_cast) (by norm_cast)
            hs hs0 hd1 hd2⟩
  have hvolU : volume (R₁ ∪ R₂) = 3 := by
    have hdisj : Disjoint R₁ R₂ := Set.disjoint_left.mpr fun z h1 h2 ↦ by
      linarith [(h1 0 (Set.mem_univ 0)).2, (h2 0 (Set.mem_univ 0)).1]
    have hm2 : MeasurableSet R₂ :=
      MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ico
    have h1 : volume R₁ = 2 := by rw [volume_pi_pi, Fin.prod_univ_two]; simp [Real.volume_Ico]
    have h2 : volume R₂ = 1 := by
      rw [volume_pi_pi, Fin.prod_univ_two]; simp [Real.volume_Ico]; norm_num
    rw [measure_union hdisj hm2, h1, h2]; norm_num
  rw [hpre, Measure.real, Measure.addHaar_preimage_linearEquiv, det_quadricCoordEquiv_symm, hvolU,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Singular witness (`A₁`-singularity `k[x^2, xy, y^2]`): over any field `k` of characteristic
`p > 0`, the Hilbert–Kunz multiplicity equals `3 / 2`. -/
theorem hasHilbertKunzMultiplicity_quadricCone {k : Type*} [Field k] {p : ℕ} [ExpChar k p]
    (hp : 1 < p) :
    Ideal.HasHilbertKunzMultiplicity (irrelevantIdeal k AddSubmonoid.quadricCone) p 2 (3 / 2) := by
  have h := hasHilbertKunzMultiplicity_irrelevantIdeal_volume_real (k := k) hp
    AddSubmonoid.fg_quadricCone quadricCone_sat
  rwa [volume_real_hilbertKunzPolytope_quadricCone] at h

/-- Singular witness (`A₁`-singularity `k[x^2, xy, y^2]`): over any field `k` (perfect or
imperfect) of characteristic `p > 0`, the $F$-signature equals `1 / 2`. -/
theorem hasFSignature_quadricCone {k : Type*} [Field k] {p : ℕ} [ExpChar k p] (hp : 1 < p) :
    Ring.HasFSignature p 2 (irrelevantIdeal k AddSubmonoid.quadricCone) (1 / 2) := by
  have h := hasFSignature_irrelevantIdeal_volume_real (k := k) hp
    AddSubmonoid.fg_quadricCone quadricCone_sat AddSubmonoid.full_quadricCone
  rwa [volume_real_fSignaturePolytope_quadricCone] at h

/-- Strict separation on the normal toric surface singularity `k[x^2, xy, y^2]`:
`s = 1 / 2 < 1 < 3 / 2 = e_HK` for every prime `p`. -/
theorem fSignature_lt_hilbertKunzMultiplicity_quadricCone {k : Type*} [Field k] {p : ℕ}
    [ExpChar k p] (hp : 1 < p) :
    Ring.fSignature p 2 (irrelevantIdeal k AddSubmonoid.quadricCone) <
      Ideal.hilbertKunzMultiplicity (irrelevantIdeal k AddSubmonoid.quadricCone) p 2 := by
  rw [(hasFSignature_quadricCone (k := k) hp).fSignature_eq,
    (hasHilbertKunzMultiplicity_quadricCone (k := k) hp).hilbertKunzMultiplicity_eq]
  norm_num

end Witnesses

end AddMonoidAlgebra

end PaperLib
