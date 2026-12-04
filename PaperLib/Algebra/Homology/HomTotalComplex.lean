module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Module.Projective

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Hom Total Cochain Complex and Zero-Differential Cohomology Isomorphism

Given a `ℤ`-indexed chain complex `P` and a `ℤ`-indexed cochain complex `Q` of `R`-modules over a
commutative ring `R`, this module constructs the product totalization `ChainComplex.totHom P Q` of
the Hom double cochain complex, bridges it to Mathlib's `CochainComplex.linearHomComplex`, and
establishes the cohomology identification when `P` has zero differentials and projective terms
(Mac Lane, *Homology*, Ch. III; Weibel, *An Introduction to Homological Algebra*, §2.7 and §3.6):

1. **Product Hom totalization and bifunctoriality**: `ChainComplex.TotHomObj`,
   `ChainComplex.totHomDiff`, `ChainComplex.totHom`, `ChainComplex.totHomMapLeft`, and
   `ChainComplex.totHomMapRight`, with complete differential and functoriality simp APIs.
2. **Canonical comparison with `CochainComplex.linearHomComplex`**:
   `ChainComplex.totHomIsoLinearHomComplex` constructs an explicit isomorphism of cochain complexes
   `totHom P Q ≅ CochainComplex.linearHomComplex R ((cochainComplexEquivalence _).functor.obj P) Q`
   with elementwise evaluation lemmas on cochains.
3. **Zero-differential cohomology isomorphism**: when `M` has zero differentials and degreewise
   projective terms, `ChainComplex.zeroDiffHomologyToProd` is an isomorphism
   `ChainComplex.zeroDiffHomologyIso` identifying `H^n(Tot(Hom(M, Q)))` with
   `∏_{p + q = n} Hom_R(M_p, H^q(Q))`, transparently characterized on cocycles via
   `ChainComplex.zeroDiffHomologyToProd_homologyπ_apply`.

## Main declarations

* `ChainComplex.TotHomObj`, `ChainComplex.totHomDiff`, `ChainComplex.totHomDiff_apply`,
  `ChainComplex.totHomDiff_of_ne`, `ChainComplex.totHom`, `ChainComplex.totHom_d_apply`,
  `ChainComplex.totHom_d_apply_of_zero_d`: product totalization of the Hom double cochain complex.
* `ChainComplex.totHomMapLeft`, `ChainComplex.totHomMapRight`: contravariant and covariant
  functoriality of `totHom`.
* `ChainComplex.totHomIsoLinearHomComplex`, `ChainComplex.totHomIsoLinearHomComplex_hom_f_v`,
  `ChainComplex.totHomIsoLinearHomComplex_inv_f_apply`: canonical isomorphism with Mathlib's
  `CochainComplex.linearHomComplex`.
* `ChainComplex.zeroDiffCyclesToProd`, `ChainComplex.zeroDiffHomologyToProd`,
  `ChainComplex.homologyπ_comp_zeroDiffHomologyToProd`,
  `ChainComplex.zeroDiffHomologyToProd_homologyπ_apply`,
  `ChainComplex.isIso_zeroDiffHomologyToProd`, `ChainComplex.zeroDiffHomologyIso`,
  `ChainComplex.zeroDiffHomologyIso_hom`: cohomology identification when `M` has zero differentials
  and projective terms.
-/

public section

open CategoryTheory Limits

namespace ChainComplex

universe v u

section TotHom

variable {R : Type u} [CommRing R]

/-- The degree-`n` object `∏_{p + q = n} Hom_R(P_p, Q^q)` of the Hom total cochain complex of a
chain complex `P` and a cochain complex `Q` of `R`-modules. -/
abbrev TotHomObj (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) : Type v :=
  ∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }, (P.X pq.1.1 ⟶ Q.X pq.1.2)

/-- The signed differential `Tot^n(Hom(P, Q)) ⟶ Tot^m(Hom(P, Q))`, given for `m = n + 1` by
`(D f)_{p, q} = d_Q ∘ f_{p, q - 1} - (-1)^n f_{p - 1, q} ∘ d_P`. -/
@[expose]
noncomputable def totHomDiff (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n m : ℤ) :
    ModuleCat.of R (TotHomObj P Q n) ⟶ ModuleCat.of R (TotHomObj P Q m) :=
  if h : n + 1 = m then
    ModuleCat.ofHom
      { toFun := fun f ⟨⟨p, q⟩, hpq⟩ ↦
          (f ⟨⟨p, q - 1⟩, by omega⟩ ≫ Q.d (q - 1) q) -
            n.negOnePow • (P.d p (p - 1) ≫ f ⟨⟨p - 1, q⟩, by omega⟩)
        map_add' := fun f g ↦ by
          ext ⟨⟨p, q⟩, hpq⟩ : 1
          simp only [Pi.add_apply, Preadditive.add_comp, Preadditive.comp_add, smul_add]
          abel
        map_smul' := fun r f ↦ by
          ext ⟨⟨p, q⟩, hpq⟩ : 1
          simp only [Pi.smul_apply, Linear.smul_comp, Linear.comp_smul,
            smul_comm n.negOnePow r, RingHom.id_apply, smul_sub] }
  else 0

/-- Evaluation of `totHomDiff` in adjacent degrees `n + 1 = m`. -/
@[simp, grind =]
theorem totHomDiff_apply (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n m : ℤ) (hnm : n + 1 = m)
    (f : TotHomObj P Q n) (p q : ℤ) (hpq : p + q = m) :
    (totHomDiff P Q n m).hom f ⟨⟨p, q⟩, hpq⟩ =
      (f ⟨⟨p, q - 1⟩, by omega⟩ ≫ Q.d (q - 1) q) -
        n.negOnePow • (P.d p (p - 1) ≫ f ⟨⟨p - 1, q⟩, by omega⟩) := by
  simp only [totHomDiff, hnm, ↓reduceDIte]
  rfl

/-- `totHomDiff` vanishes outside adjacent degrees `n + 1 = m`. -/
@[simp]
theorem totHomDiff_of_ne (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n m : ℤ) (hnm : n + 1 ≠ m) :
    totHomDiff P Q n m = 0 := by
  simp only [totHomDiff, hnm, ↓reduceDIte]

/-- The product totalization `Tot(Hom(P, Q))` of the Hom double cochain complex of a chain complex
`P` and a cochain complex `Q` of `R`-modules. -/
@[expose]
noncomputable def totHom (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) : CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (TotHomObj P Q n)
  d n m := totHomDiff P Q n m
  shape n m hnm := by
    have hne : n + 1 ≠ m := by simpa [ComplexShape.up_Rel] using hnm
    exact totHomDiff_of_ne P Q n m hne
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.up_Rel] at hij hjk
    ext f ⟨⟨p, q⟩, hpq⟩ : 3
    change (totHomDiff P Q j k).hom ((totHomDiff P Q i j).hom f) ⟨⟨p, q⟩, hpq⟩ = 0
    rw [totHomDiff_apply P Q j k hjk _ p q hpq,
      totHomDiff_apply P Q i j hij f p (q - 1) (by omega),
      totHomDiff_apply P Q i j hij f (p - 1) q (by omega)]
    have hji : j = i + 1 := hij.symm
    subst hji
    simp only [Preadditive.sub_comp, Category.assoc, HomologicalComplex.d_comp_d,
      Limits.comp_zero, Preadditive.comp_sub, Linear.units_smul_comp, Linear.comp_units_smul,
      HomologicalComplex.d_comp_d_assoc, Limits.zero_comp, smul_zero, sub_zero, zero_sub,
      Int.negOnePow_succ, Units.neg_smul]
    abel

/-- Evaluation of the total differential `(totHom P Q).d n m` in adjacent degrees `n + 1 = m`. -/
@[simp, grind =]
theorem totHom_d_apply (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n m : ℤ) (hnm : n + 1 = m)
    (f : TotHomObj P Q n) (p q : ℤ) (hpq : p + q = m) :
    ((totHom P Q).d n m).hom f ⟨⟨p, q⟩, hpq⟩ =
      (f ⟨⟨p, q - 1⟩, by omega⟩ ≫ Q.d (q - 1) q) -
        n.negOnePow • (P.d p (p - 1) ≫ f ⟨⟨p - 1, q⟩, by omega⟩) :=
  totHomDiff_apply P Q n m hnm f p q hpq

/-- When `M` has zero differentials, the total differential `(totHom M Q).d n m` reduces to
postcomposition with `Q.d`. -/
theorem totHom_d_apply_of_zero_d (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0)
    (n m : ℤ) (hnm : n + 1 = m) (f : TotHomObj M Q n)
    (p q : ℤ) (hpq : p + q = m) :
    ((totHom M Q).d n m).hom f ⟨⟨p, q⟩, hpq⟩ =
      f ⟨⟨p, q - 1⟩, by omega⟩ ≫ Q.d (q - 1) q := by
  rw [totHom_d_apply M Q n m hnm f p q hpq, hMd, zero_comp, smul_zero, sub_zero]

/-- Contravariant functoriality of `totHom` in the chain complex `P`. -/
noncomputable def totHomMapLeft {P₁ P₂ : ChainComplex (ModuleCat.{v} R) ℤ}
    (α : P₁ ⟶ P₂) (Q : CochainComplex (ModuleCat.{v} R) ℤ) :
    totHom P₂ Q ⟶ totHom P₁ Q where
  f n := ModuleCat.ofHom
    ({ toFun := fun φ pq ↦ α.f pq.1.1 ≫ φ pq
       map_add' := fun _ _ ↦ by funext pq; simp only [Pi.add_apply, Preadditive.comp_add]
       map_smul' := fun _ _ ↦ by
         funext pq; simp only [Pi.smul_apply, RingHom.id_apply, Linear.comp_smul] } :
      TotHomObj P₂ Q n →ₗ[R] TotHomObj P₁ Q n)
  comm' i j hij := by
    ext φ : 2
    funext ⟨⟨p, q⟩, hpq⟩
    change ((totHom P₁ Q).d i j).hom (fun pq ↦ α.f pq.1.1 ≫ φ pq) ⟨⟨p, q⟩, hpq⟩ =
      α.f p ≫ ((totHom P₂ Q).d i j).hom φ ⟨⟨p, q⟩, hpq⟩
    rw [totHom_d_apply P₂ Q i j hij φ p q hpq,
      totHom_d_apply P₁ Q i j hij (fun pq ↦ α.f pq.1.1 ≫ φ pq) p q hpq]
    simp only [Preadditive.comp_sub, Category.assoc, Linear.comp_units_smul]
    congr 2
    rw [← α.comm_assoc p (p - 1)]

/-- Componentwise evaluation of `totHomMapLeft`. -/
@[simp, grind =]
theorem totHomMapLeft_f_apply {P₁ P₂ : ChainComplex (ModuleCat.{v} R) ℤ}
    (α : P₁ ⟶ P₂) (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (φ : TotHomObj P₂ Q n) (pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }) :
    ((totHomMapLeft α Q).f n).hom φ pq = α.f pq.1.1 ≫ φ pq := by rfl

/-- `totHomMapLeft` sends the identity morphism to the identity morphism. -/
@[simp, grind =]
theorem totHomMapLeft_id (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) :
    totHomMapLeft (𝟙 P) Q = 𝟙 (totHom P Q) := by
  ext n φ : 3
  funext pq
  exact Category.id_comp (φ pq)

/-- `totHomMapLeft` reverses composition of chain maps. -/
@[simp, grind =]
theorem totHomMapLeft_comp {P₁ P₂ P₃ : ChainComplex (ModuleCat.{v} R) ℤ}
    (α : P₁ ⟶ P₂) (β : P₂ ⟶ P₃) (Q : CochainComplex (ModuleCat.{v} R) ℤ) :
    totHomMapLeft (α ≫ β) Q = totHomMapLeft β Q ≫ totHomMapLeft α Q := by
  ext n φ : 3
  funext pq
  exact Category.assoc (α.f pq.1.1) (β.f pq.1.1) (φ pq)

/-- Covariant functoriality of `totHom` in the cochain complex `Q`. -/
noncomputable def totHomMapRight (P : ChainComplex (ModuleCat.{v} R) ℤ)
    {Q₁ Q₂ : CochainComplex (ModuleCat.{v} R) ℤ} (β : Q₁ ⟶ Q₂) :
    totHom P Q₁ ⟶ totHom P Q₂ where
  f n := ModuleCat.ofHom
    ({ toFun := fun φ pq ↦ φ pq ≫ β.f pq.1.2
       map_add' := fun _ _ ↦ by funext pq; simp only [Pi.add_apply, Preadditive.add_comp]
       map_smul' := fun _ _ ↦ by
         funext pq; simp only [Pi.smul_apply, RingHom.id_apply, Linear.smul_comp] } :
      TotHomObj P Q₁ n →ₗ[R] TotHomObj P Q₂ n)
  comm' i j hij := by
    ext φ : 2
    funext ⟨⟨p, q⟩, hpq⟩
    change ((totHom P Q₂).d i j).hom (fun pq ↦ φ pq ≫ β.f pq.1.2) ⟨⟨p, q⟩, hpq⟩ =
      ((totHom P Q₁).d i j).hom φ ⟨⟨p, q⟩, hpq⟩ ≫ β.f q
    rw [totHom_d_apply P Q₁ i j hij φ p q hpq,
      totHom_d_apply P Q₂ i j hij (fun pq ↦ φ pq ≫ β.f pq.1.2) p q hpq]
    simp only [Preadditive.sub_comp, Category.assoc, Linear.units_smul_comp, β.comm (q - 1) q]

/-- Componentwise evaluation of `totHomMapRight`. -/
@[simp, grind =]
theorem totHomMapRight_f_apply (P : ChainComplex (ModuleCat.{v} R) ℤ)
    {Q₁ Q₂ : CochainComplex (ModuleCat.{v} R) ℤ} (β : Q₁ ⟶ Q₂) (n : ℤ)
    (φ : TotHomObj P Q₁ n) (pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }) :
    ((totHomMapRight P β).f n).hom φ pq = φ pq ≫ β.f pq.1.2 := by rfl

/-- `totHomMapRight` sends the identity morphism to the identity morphism. -/
@[simp, grind =]
theorem totHomMapRight_id (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) :
    totHomMapRight P (𝟙 Q) = 𝟙 (totHom P Q) := by
  ext n φ : 3
  funext pq
  exact Category.comp_id (φ pq)

/-- `totHomMapRight` preserves composition of cochain maps. -/
@[simp, grind =]
theorem totHomMapRight_comp (P : ChainComplex (ModuleCat.{v} R) ℤ)
    {Q₁ Q₂ Q₃ : CochainComplex (ModuleCat.{v} R) ℤ} (β : Q₁ ⟶ Q₂) (γ : Q₂ ⟶ Q₃) :
    totHomMapRight P (β ≫ γ) = totHomMapRight P β ≫ totHomMapRight P γ := by
  ext n φ : 3
  funext pq
  exact (Category.assoc (φ pq) (β.f pq.1.2) (γ.f pq.1.2)).symm

end TotHom

section LinearHomComplexBridge

variable {R : Type u} [CommRing R]

private noncomputable def cochainEquivXIso (P : ChainComplex (ModuleCat.{v} R) ℤ) (i i' : ℤ)
    (h : -i = i') :
    ((ChainComplex.cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj P).X i ≅ P.X i' :=
  P.restrictionXIso ComplexShape.embeddingUpIntDownInt (i := i) (i' := i') (by simpa using h)

private noncomputable def totHomToCochain (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    TotHomObj P Q n →ₗ[R]
      CochainComplex.HomComplex.Cochain
        ((ChainComplex.cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj P) Q n where
  toFun f :=
    CochainComplex.HomComplex.Cochain.mk fun i q hiq ↦
      (cochainEquivXIso P i (-i) rfl).hom ≫ f ⟨⟨-i, q⟩, by omega⟩
  map_add' f g := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro i q hiq
    simp only [CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.add_v,
      Pi.add_apply, Preadditive.comp_add]
  map_smul' r f := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro i q hiq
    simp only [CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.smul_v,
      Pi.smul_apply, RingHom.id_apply, Linear.comp_smul]

private noncomputable def cochainToTotHom (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    CochainComplex.HomComplex.Cochain
      ((ChainComplex.cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj P) Q n →ₗ[R]
      TotHomObj P Q n where
  toFun z pq :=
    (cochainEquivXIso P (-pq.1.1) pq.1.1 (neg_neg pq.1.1)).inv ≫
      z.v (-pq.1.1) pq.1.2 (by have := pq.2; omega)
  map_add' z₁ z₂ := by
    funext pq
    simp only [CochainComplex.HomComplex.Cochain.add_v, Pi.add_apply, Preadditive.comp_add]
  map_smul' r z := by
    funext pq
    simp only [CochainComplex.HomComplex.Cochain.smul_v, Pi.smul_apply, RingHom.id_apply,
      Linear.comp_smul]

private noncomputable def totHomLinearHomComplexDegreeIso
    (P : ChainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    (totHom P Q).X n ≅
      (CochainComplex.linearHomComplex R
        ((ChainComplex.cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj P) Q).X n where
  hom := ModuleCat.ofHom (totHomToCochain P Q n)
  inv := ModuleCat.ofHom (cochainToTotHom P Q n)
  hom_inv_id := by
    ext f : 2
    funext ⟨⟨p, q⟩, hpq⟩
    change (cochainEquivXIso P (-p) p (neg_neg p)).inv ≫
      (cochainEquivXIso P (-p) (- -p) rfl).hom ≫ f ⟨⟨- -p, q⟩, by omega⟩ = f ⟨⟨p, q⟩, hpq⟩
    have haux : ∀ (p' : ℤ) (hp' : p' = p) (hpq' : p' + q = n),
        (cochainEquivXIso P (-p) p (neg_neg p)).inv ≫
          (cochainEquivXIso P (-p) p' (by omega)).hom ≫ f ⟨⟨p', q⟩, hpq'⟩ =
            f ⟨⟨p, q⟩, hpq⟩ := by
      rintro _ rfl hpq'
      rw [Iso.inv_hom_id_assoc]
    exact haux (- -p) (neg_neg p) (by omega)
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply CochainComplex.HomComplex.Cochain.ext
    intro i q hiq
    change (cochainEquivXIso P i (-i) rfl).hom ≫
      (cochainEquivXIso P (- -i) (-i) (neg_neg (-i))).inv ≫ z.v (- -i) q (by omega) = z.v i q hiq
    have haux : ∀ (i' : ℤ) (hi' : i' = i) (hiq' : i' + n = q),
        (cochainEquivXIso P i (-i) rfl).hom ≫
          (cochainEquivXIso P i' (-i) (by omega)).inv ≫ z.v i' q hiq' = z.v i q hiq := by
      rintro _ rfl hiq'
      rw [Iso.hom_inv_id_assoc]
    exact haux (- -i) (neg_neg i) (by omega)

/-- Canonical isomorphism of cochain complexes bridging `ChainComplex.totHom P Q` to Mathlib's
`CochainComplex.linearHomComplex` applied to the cochain-complex equivalent of `P` and `Q`. -/
noncomputable def totHomIsoLinearHomComplex (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) :
    totHom P Q ≅
      CochainComplex.linearHomComplex R
        ((ChainComplex.cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj P) Q :=
  HomologicalComplex.Hom.isoOfComponents (totHomLinearHomComplexDegreeIso P Q) fun n m hnm ↦ by
    rw [ComplexShape.up_Rel] at hnm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply CochainComplex.HomComplex.Cochain.ext
    intro i q hiq
    let e := ComplexShape.embeddingUpIntDownInt
    let F := (ChainComplex.cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj P
    have hδ := CochainComplex.HomComplex.δ_v (F := F) (G := Q) n m hnm
      (totHomToCochain P Q n f) i q hiq (q - 1) (i + 1) rfl rfl
    change (CochainComplex.HomComplex.δ n m (totHomToCochain P Q n f)).v i q hiq =
      (cochainEquivXIso P i (-i) rfl).hom ≫ ((totHom P Q).d n m).hom f ⟨⟨-i, q⟩, by omega⟩
    rw [totHom_d_apply P Q n m hnm f (-i) q (by omega), hδ]
    change ((cochainEquivXIso P i (-i) rfl).hom ≫
          f ⟨⟨-i, q - 1⟩, by omega⟩) ≫ Q.d (q - 1) q +
        m.negOnePow • F.d i (i + 1) ≫
          ((cochainEquivXIso P (i + 1) (-(i + 1)) rfl).hom ≫
            f ⟨⟨-(i + 1), q⟩, by omega⟩) =
      (cochainEquivXIso P i (-i) rfl).hom ≫
        ((f ⟨⟨-i, q - 1⟩, by omega⟩ ≫ Q.d (q - 1) q) -
          n.negOnePow • (P.d (-i) (-i - 1) ≫ f ⟨⟨-i - 1, q⟩, by omega⟩))
    have hdF : F.d i (i + 1) ≫ (cochainEquivXIso P (i + 1) (-i - 1) (by omega)).hom =
        (cochainEquivXIso P i (-i) rfl).hom ≫ P.d (-i) (-i - 1) := by
      change (P.restriction e).d i (i + 1) ≫
          (P.restrictionXIso e (i := i + 1) (i' := -i - 1) (by simp [e]; omega)).hom =
        (P.restrictionXIso e (i := i) (i' := -i) (by simp [e])).hom ≫ P.d (-i) (-i - 1)
      rw [P.restriction_d_eq e (i := i) (j := i + 1) (i' := -i) (j' := -i - 1)
        (by simp [e]) (by simp [e]; omega), Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have hidx : ∀ (p' : ℤ) (hp' : p' = -i - 1) (hpq' : p' + q = n),
        F.d i (i + 1) ≫
          ((cochainEquivXIso P (i + 1) p' (by omega)).hom ≫ f ⟨⟨p', q⟩, hpq'⟩) =
        (cochainEquivXIso P i (-i) rfl).hom ≫
          (P.d (-i) (-i - 1) ≫ f ⟨⟨-i - 1, q⟩, by omega⟩) := by
      rintro _ rfl hpq'
      rw [← Category.assoc, hdF, Category.assoc]
    rw [hidx (-(i + 1)) (by omega) (by omega)]
    have hm : m = n + 1 := hnm.symm
    subst hm
    rw [Preadditive.comp_sub, Category.assoc, Linear.comp_units_smul,
      Int.negOnePow_succ, Units.neg_smul]
    exact (sub_eq_add_neg _ _).symm

/-- Evaluation of the forward isomorphism `totHomIsoLinearHomComplex.hom` on cochains. -/
theorem totHomIsoLinearHomComplex_hom_f_v (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (f : TotHomObj P Q n)
    (i q : ℤ) (hiq : i + n = q) :
    (((totHomIsoLinearHomComplex P Q).hom.f n).hom f).v i q hiq =
      (P.restrictionXIso ComplexShape.embeddingUpIntDownInt (i := i) (i' := -i)
        (by simp)).hom ≫ f ⟨⟨-i, q⟩, by omega⟩ := by rfl

/-- Evaluation of the inverse isomorphism `totHomIsoLinearHomComplex.inv` on cochains. -/
theorem totHomIsoLinearHomComplex_inv_f_apply (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((ChainComplex.cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj P) Q n)
    (pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }) :
    ((totHomIsoLinearHomComplex P Q).inv.f n).hom z pq =
      (P.restrictionXIso ComplexShape.embeddingUpIntDownInt (i := -pq.1.1) (i' := pq.1.1)
        (by simp)).inv ≫ z.v (-pq.1.1) pq.1.2 (by have := pq.2; omega) := by rfl

end LinearHomComplexBridge

section ZeroDifferential

variable {R : Type u} [CommRing R]

private lemma cycle_comp_d_eq_zero_of_zero_d (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0)
    (n : ℤ) (g : TotHomObj M Q n) (hg : ((totHom M Q).d n (n + 1)).hom g = 0)
    (pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }) :
    g pq ≫ Q.d pq.1.2 (pq.1.2 + 1) = 0 := by
  rcases pq with ⟨⟨p, q⟩, hpq⟩
  obtain ⟨q', rfl⟩ : ∃ q' : ℤ, q = q' - 1 := ⟨q + 1, by omega⟩
  have h1 := congrFun hg ⟨⟨p, q'⟩, by dsimp at hpq ⊢; omega⟩
  rw [totHom_d_apply_of_zero_d M Q hMd n (n + 1) rfl g p q' (by dsimp at hpq; omega)] at h1
  have hq' : q' - 1 + 1 = q' := by omega
  dsimp
  rwa [hq']

/-- When `M` has zero differentials, every component `c_{p, q} : M_p ⟶ Q^q` of a total cocycle
`c : (totHom M Q).cycles n` satisfies `c_{p, q} ≫ Q.d q (q + 1) = 0`. -/
lemma totHom_iCycles_comp_d_eq_zero (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0)
    (n : ℤ) (c : (totHom M Q).cycles n)
    (pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }) :
    ((totHom M Q).iCycles n).hom c pq ≫ Q.d pq.1.2 (pq.1.2 + 1) = 0 := by
  refine cycle_comp_d_eq_zero_of_zero_d M Q hMd n (((totHom M Q).iCycles n).hom c) ?_ pq
  change (((totHom M Q).iCycles n ≫ (totHom M Q).d n (n + 1)).hom c) = 0
  rw [HomologicalComplex.iCycles_d, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- Cycle-level map from `(totHom M Q).cycles n` to `∏_{p + q = n} Hom_R(M_p, H^q(Q))` when `M`
has zero differentials, lifting each component `c_{p, q} : M_p ⟶ Q^q` to `Q.cycles q` and
composing with `Q.homologyπ q`. -/
noncomputable def zeroDiffCyclesToProd (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0) (n : ℤ) :
    (totHom M Q).cycles n ⟶
      ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
        (M.X pq.1.1 ⟶ Q.homology pq.1.2)) :=
  ModuleCat.ofHom
    ({ toFun := fun c pq ↦
         Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (pq.1.2 + 1)
           (by simp only [CochainComplex.next])
           (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq) ≫ Q.homologyπ pq.1.2
       map_add' := fun c₁ c₂ ↦ by
         funext pq
         have h :
             Q.liftCycles (((totHom M Q).iCycles n).hom (c₁ + c₂) pq) (pq.1.2 + 1)
               (by simp only [CochainComplex.next])
               (totHom_iCycles_comp_d_eq_zero M Q hMd n (c₁ + c₂) pq) =
             Q.liftCycles (((totHom M Q).iCycles n).hom c₁ pq) (pq.1.2 + 1)
               (by simp only [CochainComplex.next])
               (totHom_iCycles_comp_d_eq_zero M Q hMd n c₁ pq) +
             Q.liftCycles (((totHom M Q).iCycles n).hom c₂ pq) (pq.1.2 + 1)
               (by simp only [CochainComplex.next])
               (totHom_iCycles_comp_d_eq_zero M Q hMd n c₂ pq) := by
           rw [← cancel_mono (Q.iCycles pq.1.2), Preadditive.add_comp,
             HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i,
             HomologicalComplex.liftCycles_i, map_add]
           rfl
         rw [h, Preadditive.add_comp]; rfl
       map_smul' := fun r c ↦ by
         funext pq
         have h :
             Q.liftCycles (((totHom M Q).iCycles n).hom (r • c) pq) (pq.1.2 + 1)
               (by simp only [CochainComplex.next])
               (totHom_iCycles_comp_d_eq_zero M Q hMd n (r • c) pq) =
             r • Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (pq.1.2 + 1)
               (by simp only [CochainComplex.next])
               (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq) := by
           rw [← cancel_mono (Q.iCycles pq.1.2), Linear.smul_comp,
             HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, map_smul]
           rfl
         rw [h, Linear.smul_comp]; rfl } :
      (totHom M Q).cycles n →ₗ[R]
        ∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }, (M.X pq.1.1 ⟶ Q.homology pq.1.2))

/-- Componentwise evaluation of `zeroDiffCyclesToProd` on a total cocycle `c`. -/
@[simp, grind =]
theorem zeroDiffCyclesToProd_apply (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0) (n : ℤ)
    (c : (totHom M Q).cycles n) (pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }) :
    (zeroDiffCyclesToProd M Q hMd n).hom c pq =
      Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (pq.1.2 + 1)
        (by simp only [CochainComplex.next])
        (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq) ≫ Q.homologyπ pq.1.2 := by rfl

private lemma toCycles_comp_zeroDiffCyclesToProd (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0) (n : ℤ) :
    (totHom M Q).toCycles (n - 1) n ≫ zeroDiffCyclesToProd M Q hMd n = 0 := by
  ext f : 2
  funext pq
  let c := ((totHom M Q).toCycles (n - 1) n).hom f
  change Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (pq.1.2 + 1)
    (by simp only [CochainComplex.next])
    (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq) ≫ Q.homologyπ pq.1.2 = 0
  have hd : ((totHom M Q).iCycles n).hom c pq =
      f ⟨⟨pq.1.1, pq.1.2 - 1⟩, by omega⟩ ≫ Q.d (pq.1.2 - 1) pq.1.2 := by
    change ((totHom M Q).toCycles (n - 1) n ≫ (totHom M Q).iCycles n).hom f pq = _
    rw [HomologicalComplex.toCycles_i]
    exact totHom_d_apply_of_zero_d M Q hMd (n - 1) n (by omega) f pq.1.1 pq.1.2 pq.2
  have hlift : Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (pq.1.2 + 1)
      (by simp only [CochainComplex.next])
      (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq) =
      f ⟨⟨pq.1.1, pq.1.2 - 1⟩, by omega⟩ ≫ Q.toCycles (pq.1.2 - 1) pq.1.2 := by
    rw [← cancel_mono (Q.iCycles pq.1.2)]
    simp only [hd, HomologicalComplex.liftCycles_i, Category.assoc, HomologicalComplex.toCycles_i]
  rw [hlift, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

/-- Canonical map `H^n(Tot(Hom(M, Q))) ⟶ ∏_{p + q = n} Hom_R(M_p, H^q(Q))` when `M` has zero
differentials, induced on cohomology by `zeroDiffCyclesToProd`. -/
noncomputable def zeroDiffHomologyToProd (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0) (n : ℤ) :
    (totHom M Q).homology n ⟶
      ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
        (M.X pq.1.1 ⟶ Q.homology pq.1.2)) :=
  (CokernelCofork.IsColimit.desc'
    ((totHom M Q).homologyIsCokernel (n - 1) n (by simp only [CochainComplex.prev]))
    (zeroDiffCyclesToProd M Q hMd n) (toCycles_comp_zeroDiffCyclesToProd M Q hMd n)).1

/-- Precomposing `zeroDiffHomologyToProd` with `homologyπ` recovers `zeroDiffCyclesToProd`. -/
@[simp, grind =]
theorem homologyπ_comp_zeroDiffHomologyToProd (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0) (n : ℤ) :
    (totHom M Q).homologyπ n ≫ zeroDiffHomologyToProd M Q hMd n =
      zeroDiffCyclesToProd M Q hMd n :=
  (CokernelCofork.IsColimit.desc'
    ((totHom M Q).homologyIsCokernel (n - 1) n (by simp only [CochainComplex.prev]))
    (zeroDiffCyclesToProd M Q hMd n) (toCycles_comp_zeroDiffCyclesToProd M Q hMd n)).2

/-- Cocycle-level evaluation of `zeroDiffHomologyToProd`: the cohomology class of a cocycle `c` maps
at `(p, q)` to the induced homomorphism `M_p ⟶ H^q(Q)`. -/
@[simp]
theorem zeroDiffHomologyToProd_homologyπ_apply (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0) (n : ℤ)
    (c : (totHom M Q).cycles n) (pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }) :
    (zeroDiffHomologyToProd M Q hMd n).hom (((totHom M Q).homologyπ n).hom c) pq =
      Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (pq.1.2 + 1)
        (by simp only [CochainComplex.next])
        (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq) ≫ Q.homologyπ pq.1.2 := by
  change ((totHom M Q).homologyπ n ≫ zeroDiffHomologyToProd M Q hMd n).hom c pq = _
  rw [homologyπ_comp_zeroDiffHomologyToProd, zeroDiffCyclesToProd_apply]

private lemma mono_zeroDiffHomologyToProd (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0)
    (hMproj : ∀ p : ℤ, Module.Projective R (M.X p)) (n : ℤ) :
    Mono (zeroDiffHomologyToProd M Q hMd n) := by
  rw [ModuleCat.mono_iff_injective]
  intro x₁ x₂ hx
  have hsub : (zeroDiffHomologyToProd M Q hMd n).hom (x₁ - x₂) = 0 := by
    rw [map_sub, hx, sub_self]
  suffices x₁ - x₂ = 0 by exact sub_eq_zero.mp this
  obtain ⟨c, hc⟩ :=
    ((ModuleCat.epi_iff_surjective ((totHom M Q).homologyπ n)).mp inferInstance) (x₁ - x₂)
  rw [← hc]
  have hc0 : (zeroDiffCyclesToProd M Q hMd n).hom c = 0 := by
    rw [← homologyπ_comp_zeroDiffHomologyToProd M Q hMd n, ModuleCat.hom_comp,
      LinearMap.comp_apply, hc, hsub]
  have hlifting : ∀ pq' : { pq : ℤ × ℤ // pq.1 + pq.2 = n - 1 },
      ∃ f_pq : M.X pq'.1.1 ⟶ Q.X pq'.1.2,
        f_pq ≫ Q.d pq'.1.2 (pq'.1.2 + 1) =
          ((totHom M Q).iCycles n).hom c ⟨⟨pq'.1.1, pq'.1.2 + 1⟩, by have := pq'.2; omega⟩ := by
    intro pq'
    let p := pq'.1.1
    let q := pq'.1.2
    let pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n } := ⟨⟨p, q + 1⟩, by have := pq'.2; omega⟩
    let c_pq : M.X p ⟶ Q.cycles (q + 1) :=
      Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (q + 1 + 1)
        (by simp only [CochainComplex.next])
        (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq)
    have hc_pq0 : c_pq ≫ Q.homologyπ (q + 1) = 0 := congrFun hc0 pq
    let S_q := ShortComplex.mk (Q.toCycles q (q + 1)) (Q.homologyπ (q + 1))
      (HomologicalComplex.toCycles_comp_homologyπ Q _ _)
    have hexact : S_q.Exact :=
      S_q.exact_of_g_is_cokernel (Q.homologyIsCokernel q (q + 1)
        (by simp only [CochainComplex.prev, add_sub_cancel_right]))
    rw [ShortComplex.moduleCat_exact_iff] at hexact
    have hmem : ∀ m : M.X p, c_pq.hom m ∈ LinearMap.range (Q.toCycles q (q + 1)).hom := fun m ↦ by
      refine hexact (c_pq.hom m) ?_
      change (c_pq ≫ Q.homologyπ (q + 1)).hom m = 0
      rw [hc_pq0, ModuleCat.hom_zero, LinearMap.zero_apply]
    let _ := hMproj p
    let _ : Projective (M.X p) := inferInstance
    let codMap : M.X p ⟶ ModuleCat.of R (LinearMap.range (Q.toCycles q (q + 1)).hom) :=
      ModuleCat.ofHom (LinearMap.codRestrict _ c_pq.hom hmem)
    let surjMap : Q.X q ⟶ ModuleCat.of R (LinearMap.range (Q.toCycles q (q + 1)).hom) :=
      ModuleCat.ofHom (Q.toCycles q (q + 1)).hom.rangeRestrict
    have _ : Epi surjMap :=
      (ModuleCat.epi_iff_surjective _).mpr (LinearMap.surjective_rangeRestrict _)
    refine ⟨Projective.factorThru codMap surjMap, ?_⟩
    have factor_eq : Projective.factorThru codMap surjMap ≫ Q.toCycles q (q + 1) = c_pq := by
      ext m
      exact congrArg Subtype.val
        (congrArg (fun k ↦ k.hom m) (Projective.factorThru_comp codMap surjMap))
    have hfac : Projective.factorThru codMap surjMap ≫ Q.toCycles q (q + 1) ≫ Q.iCycles (q + 1) =
        c_pq ≫ Q.iCycles (q + 1) := by rw [← Category.assoc, factor_eq]
    simpa [c_pq, pq, p, q] using hfac
  let f : (totHom M Q).X (n - 1) := fun pq' ↦ (hlifting pq').choose
  have hdf : ((totHom M Q).toCycles (n - 1) n).hom f = c := by
    apply ((ModuleCat.mono_iff_injective ((totHom M Q).iCycles n)).mp inferInstance)
    change ((totHom M Q).toCycles (n - 1) n ≫ (totHom M Q).iCycles n).hom f =
      ((totHom M Q).iCycles n).hom c
    funext ⟨⟨p, q⟩, hpq⟩
    rw [HomologicalComplex.toCycles_i,
      totHom_d_apply_of_zero_d M Q hMd (n - 1) n (by omega) f p q hpq]
    have hspec := (hlifting ⟨⟨p, q - 1⟩, by dsimp at hpq; omega⟩).choose_spec
    suffices ∀ (q' : ℤ) (hq' : q - 1 + 1 = q') (hpq' : p + q' = n),
        (hlifting ⟨⟨p, q - 1⟩, by omega⟩).choose ≫ Q.d (q - 1) q' =
          ((totHom M Q).iCycles n).hom c ⟨⟨p, q'⟩, hpq'⟩ from
      this q (by omega) hpq
    rintro _ rfl hpq'
    exact hspec
  rw [← hdf]
  change ((totHom M Q).toCycles (n - 1) n ≫ (totHom M Q).homologyπ n).hom f = 0
  rw [HomologicalComplex.toCycles_comp_homologyπ]; rfl

private lemma epi_zeroDiffHomologyToProd (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0)
    (hMproj : ∀ p : ℤ, Module.Projective R (M.X p)) (n : ℤ) :
    Epi (zeroDiffHomologyToProd M Q hMd n) := by
  rw [ModuleCat.epi_iff_surjective]
  intro α
  have hlift : ∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
      ∃ c_pq : M.X pq.1.1 ⟶ Q.cycles pq.1.2, c_pq ≫ Q.homologyπ pq.1.2 = α pq := fun pq ↦ by
    let _ := hMproj pq.1.1
    let _ : Projective (M.X pq.1.1) := inferInstance
    exact ⟨Projective.factorThru (α pq) (Q.homologyπ pq.1.2),
      Projective.factorThru_comp (α pq) (Q.homologyπ pq.1.2)⟩
  let g : TotHomObj M Q n := fun pq ↦ (hlift pq).choose ≫ Q.iCycles pq.1.2
  have hgd : ((totHom M Q).d n (n + 1)).hom g = 0 := by
    funext ⟨⟨p, q⟩, hpq⟩
    rw [totHom_d_apply_of_zero_d M Q hMd n (n + 1) rfl g p q hpq]
    dsimp [g]
    rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]; rfl
  let S_ker := ShortComplex.mk ((totHom M Q).iCycles n) ((totHom M Q).d n (n + 1))
    (HomologicalComplex.iCycles_d _ _ _)
  have hker : S_ker.Exact :=
    S_ker.exact_of_f_is_kernel
      ((totHom M Q).cyclesIsKernel n (n + 1) (by simp only [CochainComplex.next]))
  rw [ShortComplex.moduleCat_exact_iff] at hker
  obtain ⟨c, hc⟩ := hker g hgd
  refine ⟨((totHom M Q).homologyπ n).hom c, ?_⟩
  change ((totHom M Q).homologyπ n ≫ zeroDiffHomologyToProd M Q hMd n).hom c = α
  rw [homologyπ_comp_zeroDiffHomologyToProd]
  funext pq
  change Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (pq.1.2 + 1)
    (by simp only [CochainComplex.next])
    (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq) ≫ Q.homologyπ pq.1.2 = α pq
  have hl : Q.liftCycles (((totHom M Q).iCycles n).hom c pq) (pq.1.2 + 1)
      (by simp only [CochainComplex.next])
      (totHom_iCycles_comp_d_eq_zero M Q hMd n c pq) = (hlift pq).choose := by
    rw [← cancel_mono (Q.iCycles pq.1.2), HomologicalComplex.liftCycles_i, hc]
  rw [hl, (hlift pq).choose_spec]

/-- When `M` has zero differentials and degreewise projective terms, `zeroDiffHomologyToProd` is
an isomorphism. -/
theorem isIso_zeroDiffHomologyToProd (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0)
    (hMproj : ∀ p : ℤ, Module.Projective R (M.X p)) (n : ℤ) :
    IsIso (zeroDiffHomologyToProd M Q hMd n) := by
  rw [isIso_iff_mono_and_epi]
  exact ⟨mono_zeroDiffHomologyToProd M Q hMd hMproj n,
    epi_zeroDiffHomologyToProd M Q hMd hMproj n⟩

/-- Cohomology isomorphism `H^n(Tot(Hom(M, Q))) ≅ ∏_{p + q = n} Hom_R(M_p, H^q(Q))` for a chain
complex `M` with zero differentials and projective terms. -/
noncomputable def zeroDiffHomologyIso (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0)
    (hMproj : ∀ p : ℤ, Module.Projective R (M.X p)) (n : ℤ) :
    (totHom M Q).homology n ≅
      ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
        (M.X pq.1.1 ⟶ Q.homology pq.1.2)) :=
  @asIso _ _ _ _ (zeroDiffHomologyToProd M Q hMd n)
    (isIso_zeroDiffHomologyToProd M Q hMd hMproj n)

/-- The forward morphism of `zeroDiffHomologyIso` is `zeroDiffHomologyToProd`. -/
@[simp, grind =]
theorem zeroDiffHomologyIso_hom (M : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (hMd : ∀ i j, M.d i j = 0)
    (hMproj : ∀ p : ℤ, Module.Projective R (M.X p)) (n : ℤ) :
    (zeroDiffHomologyIso M Q hMd hMproj n).hom = zeroDiffHomologyToProd M Q hMd n := by rfl

end ZeroDifferential

end ChainComplex
