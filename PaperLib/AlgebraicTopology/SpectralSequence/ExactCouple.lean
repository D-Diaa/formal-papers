module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.SpectralObject.Abutment
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Algebra.Homology.SpectralSequence.Reindex

import TauCeti.Algebra.Homology.SpectralSequence.Comparison

/-!
# Massey Exact Couples, Collapse Criteria, and the Five-Term Exact Sequence

Massey exact couples over a unital ring `R`, iterated derived couples and spectral sequences,
collapse criteria, single-step abutment isomorphisms, first-quadrant edge homomorphisms, and the
five-term exact sequence in an abelian category `C`.

## Main declarations

* `ExactCouple`, `ExactCouple.Hom`, `ExactCouple.d`, `ExactCouple.page`, `ExactCouple.pageFunctor`,
  `ExactCouple.derived`, `ExactCouple.derivedEQuotientIso`, `ExactCouple.derivedMap`,
  `ExactCouple.derivedFunctor`, `ExactCouple.iteratedDerived`, `ExactCouple.toSpectralSequence`,
  `ExactCouple.toSpectralSequenceFunctor`, `ExactCouple.toHomologicalSpectralSequence`,
  `ExactCouple.toCohomologicalSpectralSequence`
* `SpectralSequence.IsCollapsedFrom`, `SpectralSequence.IsCollapsedFrom.pageXIso`,
  `SpectralSequence.isCollapsedFrom_of_single_column`,
  `SpectralSequence.isCollapsedFrom_of_single_row`,
  `SpectralSequence.isCollapsedFrom_of_odd_total_isZero`,
  `Abelian.SpectralObject.singleStepAbutmentIso`
* `SpectralSequence.edgeBaseStep`, `SpectralSequence.edgeFiberStep`,
  `SpectralSequence.edgeBaseStabilizationIso`, `SpectralSequence.edgeFiberStabilizationIso`,
  `SpectralSequence.exact_edgeFiberStep_d`, `SpectralSequence.exact_d_edgeBaseStep`,
  `SpectralSequence.fiveTerm_exact`
-/

@[expose] public section
universe v u w
namespace CategoryTheory
open Category Limits

/-! ### 1. Massey exact couples, morphisms, and page complexes -/
/-- **Massey exact couple** over `R` graded by `κ` with degree shifts `(degI, degJ, degK)`. -/
structure ExactCouple (R : Type u) [Ring R] (κ : Type w) [AddCommGroup κ] (degI degJ degK : κ) where
  /-- Auxiliary graded module family `A`. -/ A : κ → ModuleCat.{v} R
  /-- Page graded module family `E`. -/ E : κ → ModuleCat.{v} R
  /-- Self-map `i : A p ⟶ A (p + degI)`. -/ i (p : κ) : A p ⟶ A (p + degI)
  /-- Map `j : A p ⟶ E (p + degJ)`. -/ j (p : κ) : A p ⟶ E (p + degJ)
  /-- Connecting map `k : E p ⟶ A (p + degK)`. -/ k (p : κ) : E p ⟶ A (p + degK)
  /-- Exactness at `A (p + degI)`. -/ exact_ij (p : κ) : Function.Exact (i p).hom (j (p + degI)).hom
  /-- Exactness at `E (p + degJ)`. -/ exact_jk (p : κ) : Function.Exact (j p).hom (k (p + degJ)).hom
  /-- Exactness at `A (p + degK)`. -/ exact_ki (p : κ) : Function.Exact (k p).hom (i (p + degK)).hom
namespace ExactCouple
private lemma exact_eqToHom_middle {R : Type u} [Ring R] {κ : Type w} {p q : κ} (h : p = q)
    {M : ModuleCat.{v} R} {N L : κ → ModuleCat.{v} R} (f : M ⟶ N p) (g : ∀ t, N t ⟶ L t)
    (hf : Function.Exact f.hom (g p).hom) :
    Function.Exact (f ≫ eqToHom (congrArg N h)).hom (g q).hom := by subst h; simpa using hf

private lemma exists_cycles_of_d_eq_zero {R : Type u} [Ring R] {κ : Type w} [AddCommGroup κ] {b : κ}
    (K : HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' b)) {q : κ} (e : K.X q)
    (he : (K.d q (q + b)) e = 0) : ∃ z : K.cycles q, (K.iCycles q) z = e := by
  let T := ShortComplex.mk (K.iCycles q) (K.d q (q + b)) (K.iCycles_d q (q + b))
  exact (T.moduleCat_exact_iff.mp (ShortComplex.exact_of_f_is_kernel T
    (K.cyclesIsKernel q (q + b) ((ComplexShape.up' b).next_eq' rfl)))) e he

private lemma homologyπ_eq_zero_iff_exists_d {R : Type u} [Ring R] {κ : Type w} [AddCommGroup κ]
    {b : κ} (K : HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' b)) {q : κ}
    (z : K.cycles q) :
    (K.homologyπ q) z = 0 ↔ ∃ e₀ : K.X (q - b), (K.d (q - b) q) e₀ = (K.iCycles q) z := by
  let T := ShortComplex.mk (K.toCycles (q - b) q) (K.homologyπ q)
    (K.toCycles_comp_homologyπ (q - b) q)
  have hT := ShortComplex.exact_of_g_is_cokernel T
    (K.homologyIsCokernel (q - b) q ((ComplexShape.up' b).prev_eq' (sub_add_cancel q b)))
  refine ⟨fun hz ↦ ?_, fun ⟨e₀, he₀⟩ ↦ ?_⟩
  · obtain ⟨e₀, he₀⟩ := (T.moduleCat_exact_iff.mp hT) z hz
    exact ⟨e₀, (congr($(K.toCycles_i (q - b) q) e₀)).symm.trans (congrArg (K.iCycles q) he₀)⟩
  · have hze := ((ModuleCat.mono_iff_injective (K.iCycles q)).mp inferInstance)
      ((congr($(K.toCycles_i (q - b) q) e₀)).trans he₀)
    exact hze ▸ congr($(K.toCycles_comp_homologyπ (q - b) q) e₀)
section CoupleAPI
variable {R : Type u} [Ring R] {κ : Type w} [AddCommGroup κ] {degI degJ degK : κ}
/-- Morphism of exact couples: graded module maps `fA`, `fE` commuting with `i`, `j`, and `k`. -/
@[ext] structure Hom (C C' : ExactCouple.{v} R κ degI degJ degK) where
  /-- Component morphisms on `A`. -/ fA (p : κ) : C.A p ⟶ C'.A p
  /-- Component morphisms on `E`. -/ fE (p : κ) : C.E p ⟶ C'.E p
  /-- `i`-naturality. -/ comm_i (p : κ) : C.i p ≫ fA (p + degI) = fA p ≫ C'.i p := by cat_disch
  /-- `j`-naturality. -/ comm_j (p : κ) : C.j p ≫ fE (p + degJ) = fA p ≫ C'.j p := by cat_disch
  /-- `k`-naturality. -/ comm_k (p : κ) : C.k p ≫ fA (p + degK) = fE p ≫ C'.k p := by cat_disch
attribute [reassoc (attr := simp)] Hom.comm_i Hom.comm_j Hom.comm_k
/-- Exact couples of fixed ring `R` and degree shifts `(degI, degJ, degK)` form a category. -/
@[simps] instance instCategory : Category (ExactCouple.{v} R κ degI degJ degK) where
  Hom := Hom; id _ := { fA _ := 𝟙 _, fE _ := 𝟙 _ }
  comp f g := { fA p := f.fA p ≫ g.fA p, fE p := f.fE p ≫ g.fE p }
attribute [simp] id_fA id_fE
attribute [reassoc, simp] comp_fA comp_fE
/-- Extensionality for morphisms of exact couples in terms of their `A`- and `E`-components. -/
@[ext] theorem hom_ext {C C' : ExactCouple.{v} R κ degI degJ degK} {f g : C ⟶ C'}
    (hA : ∀ p, f.fA p = g.fA p) (hE : ∀ p, f.fE p = g.fE p) : f = g :=
  Hom.ext (funext hA) (funext hE)
variable (C : ExactCouple.{v} R κ degI degJ degK)
/-- Exactness implies `i p ≫ j (p + degI) = 0`. -/
@[reassoc (attr := simp)] theorem i_comp_j (p : κ) : C.i p ≫ C.j (p + degI) = 0 :=
  ModuleCat.hom_ext (C.exact_ij p).linearMap_comp_eq_zero

/-- Exactness implies `j p ≫ k (p + degJ) = 0`. -/
@[reassoc (attr := simp)] theorem j_comp_k (p : κ) : C.j p ≫ C.k (p + degJ) = 0 :=
  ModuleCat.hom_ext (C.exact_jk p).linearMap_comp_eq_zero

/-- Exactness implies `k p ≫ i (p + degK) = 0`. -/
@[reassoc (attr := simp)] theorem k_comp_i (p : κ) : C.k p ≫ C.i (p + degK) = 0 :=
  ModuleCat.hom_ext (C.exact_ki p).linearMap_comp_eq_zero

@[reassoc] private lemma eqToHom_comp_i {p q : κ} (h : p = q) : eqToHom (congrArg C.A h) ≫ C.i q =
    C.i p ≫ eqToHom (congrArg C.A (congrArg (· + degI) h)) := by subst h; simp

@[reassoc] private lemma eqToHom_comp_j {p q : κ} (h : p = q) : eqToHom (congrArg C.A h) ≫ C.j q =
    C.j p ≫ eqToHom (congrArg C.E (congrArg (· + degJ) h)) := by subst h; simp

@[reassoc] private lemma eqToHom_comp_k {p q : κ} (h : p = q) : eqToHom (congrArg C.E h) ≫ C.k q =
    C.k p ≫ eqToHom (congrArg C.A (congrArg (· + degK) h)) := by subst h; simp

/-- Incoming `i`-morphism `A (p - degI) ⟶ A p` landing at index `p`. -/
def iIn (p : κ) : C.A (p - degI) ⟶ C.A p :=
  C.i (p - degI) ≫ eqToHom (congrArg C.A (sub_add_cancel p degI))

/-- Definitional unfolding of `iIn`. -/
theorem iIn_def (p : κ) :
    C.iIn p = C.i (p - degI) ≫ eqToHom (congrArg C.A (sub_add_cancel p degI)) := rfl

/-- Incoming `j`-morphism `A (p - degJ) ⟶ E p` landing at index `p`. -/
def jIn (p : κ) : C.A (p - degJ) ⟶ C.E p :=
  C.j (p - degJ) ≫ eqToHom (congrArg C.E (sub_add_cancel p degJ))

/-- Definitional unfolding of `jIn`. -/
theorem jIn_def (p : κ) :
    C.jIn p = C.j (p - degJ) ≫ eqToHom (congrArg C.E (sub_add_cancel p degJ)) := rfl

/-- Incoming `k`-morphism `E (p - degK) ⟶ A p` landing at index `p`. -/
def kIn (p : κ) : C.E (p - degK) ⟶ C.A p :=
  C.k (p - degK) ≫ eqToHom (congrArg C.A (sub_add_cancel p degK))

/-- Definitional unfolding of `kIn`. -/
theorem kIn_def (p : κ) :
    C.kIn p = C.k (p - degK) ≫ eqToHom (congrArg C.A (sub_add_cancel p degK)) := rfl

/-- Exactness of `(iIn p, j p)` centered at `A p`. -/
theorem exact_iIn_j (p : κ) : Function.Exact (C.iIn p).hom (C.j p).hom :=
  exact_eqToHom_middle (sub_add_cancel p degI) (C.i (p - degI)) C.j (C.exact_ij (p - degI))

/-- Exactness of `(jIn p, k p)` centered at `E p`. -/
theorem exact_jIn_k (p : κ) : Function.Exact (C.jIn p).hom (C.k p).hom :=
  exact_eqToHom_middle (sub_add_cancel p degJ) (C.j (p - degJ)) C.k (C.exact_jk (p - degJ))

/-- Exactness of `(kIn p, i p)` centered at `A p`. -/
theorem exact_kIn_i (p : κ) : Function.Exact (C.kIn p).hom (C.i p).hom :=
  exact_eqToHom_middle (sub_add_cancel p degK) (C.k (p - degK)) C.i (C.exact_ki (p - degK))

/-- Exactness implies `iIn p ≫ j p = 0`. -/
@[reassoc (attr := simp)] theorem iIn_comp_j (p : κ) : C.iIn p ≫ C.j p = 0 :=
  ModuleCat.hom_ext (C.exact_iIn_j p).linearMap_comp_eq_zero

/-- Exactness implies `jIn p ≫ k p = 0`. -/
@[reassoc (attr := simp)] theorem jIn_comp_k (p : κ) : C.jIn p ≫ C.k p = 0 :=
  ModuleCat.hom_ext (C.exact_jIn_k p).linearMap_comp_eq_zero

/-- Exactness implies `kIn p ≫ i p = 0`. -/
@[reassoc (attr := simp)] theorem kIn_comp_i (p : κ) : C.kIn p ≫ C.i p = 0 :=
  ModuleCat.hom_ext (C.exact_kIn_i p).linearMap_comp_eq_zero

/-- Exact-couple differential `d p : E p ⟶ E (p + (degK + degJ))` given by `k p ≫ j (p + degK)`. -/
def d (p : κ) : C.E p ⟶ C.E (p + (degK + degJ)) :=
  C.k p ≫ C.j (p + degK) ≫ eqToHom (congrArg C.E (add_assoc p degK degJ))

/-- Definitional unfolding of the couple differential `d`. -/
theorem d_def (p : κ) :
    C.d p = C.k p ≫ C.j (p + degK) ≫ eqToHom (congrArg C.E (add_assoc p degK degJ)) := rfl

/-- Square-zero law `d ≫ d = 0` for the exact-couple differential. -/
@[reassoc (attr := simp)] theorem d_comp_d_shift (p : κ) : C.d p ≫ C.d (p + (degK + degJ)) = 0 := by
  rw [d, d, assoc, assoc, eqToHom_comp_k_assoc _ (add_assoc p degK degJ),
    j_comp_k_assoc, zero_comp, comp_zero]

/-- Morphisms of exact couples commute with the couple differential `d`. -/
@[reassoc] theorem Hom.fE_comp_d {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂)
    (p : κ) : f.fE p ≫ C₂.d p = C₁.d p ≫ f.fE (p + (degK + degJ)) := by
  rw [d, d, assoc, assoc, ← eqToHom_naturality f.fE (add_assoc p degK degJ),
    ← reassoc_of% (f.comm_k p), ← reassoc_of% (f.comm_j (p + degK))]

/-- The homological complex `(E, d)` of shape `ComplexShape.up' (degK + degJ)` attached to `C`. -/
@[simps X, implicit_reducible] noncomputable def page :
    HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' (degK + degJ)) where
  X := C.E
  d p q := let _ := Classical.propDecidable (p + (degK + degJ) = q)
    if h : p + (degK + degJ) = q then C.d p ≫ eqToHom (congrArg C.E h) else 0
  shape _ _ hpq := dite_eq_right_of_eq_false (eq_false hpq)
  d_comp_d' _ _ _ hpq hqs := by dsimp [ComplexShape.up'] at hpq hqs; subst hpq hqs; simp

/-- Formula for `C.page.d p q` when `p + (degK + degJ) = q`. -/
theorem page_d_eq_of_add_eq {p q : κ} (h : p + (degK + degJ) = q) :
    C.page.d p q = C.d p ≫ eqToHom (congrArg C.E h) := dite_eq_left_of_eq_true (eq_true h)

/-- On the shifted target `p + (degK + degJ)`, the page differential agrees with `C.d p`. -/
@[simp, grind =] theorem page_d_self (p : κ) : C.page.d p (p + (degK + degJ)) = C.d p := by
  rw [page_d_eq_of_add_eq C rfl, eqToHom_refl, comp_id]

private lemma eqToHom_comp_page_d {s₁ s₂ t : κ} (h : s₁ = s₂) :
    eqToHom (congrArg C.E h) ≫ C.page.d s₂ t = C.page.d s₁ t := by subst h; simp

/-- Induced morphism of page homological complexes from a morphism of exact couples. -/
@[simps] noncomputable def pageMap {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂) :
    C₁.page ⟶ C₂.page where
  f := f.fE
  comm' p q hpq := by
    dsimp [ComplexShape.up'] at hpq; subst hpq; rw [page_d_self, page_d_self, f.fE_comp_d]

/-- Functoriality of `pageMap` on the identity morphism. -/
@[simp] theorem pageMap_id : pageMap (𝟙 C) = 𝟙 C.page := by ext p; rfl

/-- Functoriality of `pageMap` on compositions. -/
@[reassoc, simp] theorem pageMap_comp {C₁ C₂ C₃ : ExactCouple.{v} R κ degI degJ degK}
    (f : C₁ ⟶ C₂) (g : C₂ ⟶ C₃) : pageMap (f ≫ g) = pageMap f ≫ pageMap g := by ext p; rfl

variable (R κ degI degJ degK) in
/-- Functor sending an exact couple to its page homological complex. -/
@[simps] noncomputable def pageFunctor : ExactCouple.{v} R κ degI degJ degK ⥤
    HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' (degK + degJ)) where
  obj := page; map := pageMap

/-! ### 2. Derived exact couple and functoriality -/
/-- The derived `A'`-module at index `p`, defined as `LinearMap.range (C.i p).hom`. -/
def derivedA (p : κ) : ModuleCat.{v} R := ModuleCat.of R (LinearMap.range (C.i p).hom)

/-- Definitional unfolding of `derivedA`. -/
theorem derivedA_def (p : κ) : C.derivedA p = ModuleCat.of R (LinearMap.range (C.i p).hom) := rfl

/-- Canonical epimorphism `A p ⟶ derivedA p` onto `LinearMap.range (C.i p).hom`. -/
def rangeProj (p : κ) : C.A p ⟶ C.derivedA p := ModuleCat.ofHom (C.i p).hom.rangeRestrict

/-- Canonical monomorphism `derivedA p ⟶ A (p + degI)` embedding `LinearMap.range (C.i p).hom`. -/
def rangeIncl (p : κ) : C.derivedA p ⟶ C.A (p + degI) :=
  ModuleCat.ofHom (LinearMap.range (C.i p).hom).subtype

/-- Epimorphism instance for `rangeProj`. -/
instance instEpiRangeProj (p : κ) : Epi (C.rangeProj p) :=
  (ModuleCat.epi_iff_surjective _).mpr (C.i p).hom.surjective_rangeRestrict

/-- Monomorphism instance for `rangeIncl`. -/
instance instMonoRangeIncl (p : κ) : Mono (C.rangeIncl p) :=
  (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

/-- Epi-mono factorization `rangeProj p ≫ rangeIncl p = i p`. -/
@[reassoc (attr := simp)] theorem rangeProj_comp_rangeIncl (p : κ) :
    C.rangeProj p ≫ C.rangeIncl p = C.i p := rfl

/-- Evaluation of `rangeIncl p` as subtype inclusion. -/
@[simp, grind =] theorem rangeIncl_apply (p : κ) (x : LinearMap.range (C.i p).hom) :
    (C.rangeIncl p) x = x.1 := rfl

/-- Underlying value of `rangeProj p` on an element `a : C.A p`. -/
@[simp, grind =] theorem rangeProj_apply_coe (p : κ) (a : C.A p) :
    Subtype.val ((C.rangeProj p) a) = (C.i p) a := rfl

/-- Vanishing of `kIn p ≫ rangeProj p`. -/
@[reassoc (attr := simp)] theorem kIn_comp_rangeProj (p : κ) : C.kIn p ≫ C.rangeProj p = 0 := by
  rw [← cancel_mono (C.rangeIncl p), assoc, rangeProj_comp_rangeIncl, zero_comp, kIn_comp_i]

/-- Exactness of `E (p - degK) xrightarrow{kIn p} A p xrightarrow{rangeProj p} derivedA p`. -/
theorem shortComplex_kIn_rangeProj_exact (p : κ) :
    (ShortComplex.mk (C.kIn p) (C.rangeProj p) (C.kIn_comp_rangeProj p)).Exact :=
  ModuleCat.shortComplex_exact _ fun a ↦
    ⟨fun ha ↦ Set.mem_range.mpr ((C.exact_kIn_i p a).mp (congrArg Subtype.val ha)),
      by rintro ⟨e, rfl⟩; exact congr($(C.kIn_comp_rangeProj p) e)⟩

/-- The derived `i'`-morphism `derivedA p ⟶ derivedA (p + degI)`, restricting `i (p + degI)`. -/
def derivedI (p : κ) : C.derivedA p ⟶ C.derivedA (p + degI) :=
  C.rangeIncl p ≫ C.rangeProj (p + degI)

/-- Definitional unfolding of `derivedI`. -/
theorem derivedI_def (p : κ) : C.derivedI p = C.rangeIncl p ≫ C.rangeProj (p + degI) := rfl

/-- Underlying value of `derivedI p` on an element of `LinearMap.range (C.i p).hom`. -/
@[simp, grind =] theorem derivedI_apply_coe (p : κ) (x : LinearMap.range (C.i p).hom) :
    Subtype.val ((C.derivedI p) x) = (C.i (p + degI)) x.1 := rfl

/-- Every element in the image of `j p` is a cycle in `C.page`. -/
@[reassoc] theorem j_comp_page_d (p : κ) :
    C.j p ≫ C.page.d (p + degJ) (p + degJ + (degK + degJ)) = 0 := by
  rw [page_d_self, d, j_comp_k_assoc, zero_comp]

private lemma kIn_comp_j_eq_page_d (p : κ) : C.kIn p ≫ C.j p = C.page.d (p - degK) (p + degJ) := by
  rw [kIn, assoc, eqToHom_comp_j _ (sub_add_cancel p degK), page_d_eq_of_add_eq C (by abel),
    d, assoc, assoc, eqToHom_trans]

/-- Canonical cycle-class map `A p ⟶ page.homology (p + degJ)` lifting `j p` to cycles. -/
noncomputable def toPageHomology (p : κ) : C.A p ⟶ C.page.homology (p + degJ) :=
  C.page.liftCycles (C.j p) (p + degJ + (degK + degJ)) ((ComplexShape.up' _).next_eq' rfl)
    (j_comp_page_d C p) ≫ C.page.homologyπ (p + degJ)

/-- Vanishing of `kIn p ≫ toPageHomology p`. -/
@[reassoc (attr := simp)] theorem kIn_comp_toPageHomology (p : κ) :
    C.kIn p ≫ C.toPageHomology p = 0 := by
  rw [toPageHomology, ← assoc, C.page.comp_liftCycles]
  exact C.page.liftCycles_homologyπ_eq_zero_of_boundary (C.kIn p ≫ C.j p)
    (p + degJ + (degK + degJ)) ((ComplexShape.up' _).next_eq' rfl) (𝟙 _)
    (by rw [id_comp, kIn_comp_j_eq_page_d])

/-- Derived `j'`-morphism `derivedA p ⟶ page.homology (p + degJ)` sending `i p a` to `[j p a]`. -/
noncomputable def derivedJ (p : κ) : C.derivedA p ⟶ C.page.homology (p + degJ) :=
  (C.shortComplex_kIn_rangeProj_exact p).desc (C.toPageHomology p) (C.kIn_comp_toPageHomology p)

/-- Factorization `rangeProj p ≫ derivedJ p = toPageHomology p`. -/
@[reassoc (attr := simp)] theorem rangeProj_comp_derivedJ (p : κ) :
    C.rangeProj p ≫ C.derivedJ p = C.toPageHomology p :=
  (C.shortComplex_kIn_rangeProj_exact p).g_desc _ _

/-- Degree identity `p + degK = p + (degK - degI) + degI` for the derived `k'`-shift. -/
lemma k_shift_eq (p : κ) : p + degK = p + (degK - degI) + degI := by abel

/-- Cycles in `E p` map under `k p` into `ker(j)`, hence into `im(i)`. -/
lemma iCycles_comp_k_comp_j (p : κ) :
    (C.page.iCycles p ≫ C.k p ≫ eqToHom (congrArg C.A (k_shift_eq p))) ≫
      C.j (p + (degK - degI) + degI) = 0 := by
  rw [assoc, assoc, eqToHom_comp_j _ (k_shift_eq p)]
  have hd : C.k p ≫ C.j (p + degK) =
      C.page.d p (p + (degK + degJ)) ≫ eqToHom (congrArg C.E (add_assoc p degK degJ).symm) := by
    rw [page_d_self, d, assoc, assoc, eqToHom_trans, eqToHom_refl, comp_id]
  rw [reassoc_of% hd, C.page.iCycles_d_assoc, zero_comp]

/-- Map from cycles at `p` to `derivedA (p + (degK - degI))` induced by `k p`. -/
noncomputable def cyclesToDerivedA (p : κ) : C.page.cycles p ⟶ C.derivedA (p + (degK - degI)) :=
  ModuleCat.ofHom <|
    (C.page.iCycles p ≫ C.k p ≫ eqToHom (congrArg C.A (k_shift_eq p))).hom.codRestrict
      (LinearMap.range (C.i (p + (degK - degI))).hom) fun z ↦
        (C.exact_ij (p + (degK - degI)) _).mp congr($(iCycles_comp_k_comp_j C p) z)

/-- Compatibility of `cyclesToDerivedA` with `rangeIncl`. -/
@[reassoc (attr := simp)] theorem cyclesToDerivedA_comp_rangeIncl (p : κ) :
    C.cyclesToDerivedA p ≫ C.rangeIncl (p + (degK - degI)) =
      C.page.iCycles p ≫ C.k p ≫ eqToHom (congrArg C.A (k_shift_eq p)) := rfl

/-- Boundaries vanish under `cyclesToDerivedA`. -/
@[reassoc (attr := simp)] theorem toCycles_comp_cyclesToDerivedA (p : κ) :
    C.page.toCycles (p - (degK + degJ)) p ≫ C.cyclesToDerivedA p = 0 := by
  have hj : p - (degK + degJ) + degK + degJ = p := by abel
  rw [← cancel_mono (C.rangeIncl (p + (degK - degI))), assoc, cyclesToDerivedA_comp_rangeIncl,
    zero_comp, C.page.toCycles_i_assoc, page_d_eq_of_add_eq C (sub_add_cancel p (degK + degJ)), d]
  simp only [assoc, eqToHom_trans_assoc, eqToHom_comp_k_assoc _ hj, j_comp_k_assoc,
    zero_comp, comp_zero]

/-- The derived `k'`-morphism `page.homology p ⟶ derivedA (p + (degK - degI))` induced by `k p`. -/
noncomputable def derivedK (p : κ) : C.page.homology p ⟶ C.derivedA (p + (degK - degI)) :=
  (C.page.homologyIsCokernel (p - (degK + degJ)) p
    ((ComplexShape.up' (degK + degJ)).prev_eq' (sub_add_cancel p (degK + degJ)))).desc
    (CokernelCofork.ofπ (C.cyclesToDerivedA p) (C.toCycles_comp_cyclesToDerivedA p))

/-- Factorization `homologyπ p ≫ derivedK p = cyclesToDerivedA p`. -/
@[reassoc (attr := simp)] theorem homologyπ_comp_derivedK (p : κ) :
    C.page.homologyπ p ≫ C.derivedK p = C.cyclesToDerivedA p :=
  (C.page.homologyIsCokernel (p - (degK + degJ)) p
    ((ComplexShape.up' (degK + degJ)).prev_eq' (sub_add_cancel p (degK + degJ)))).fac
    (CokernelCofork.ofπ (C.cyclesToDerivedA p) (C.toCycles_comp_cyclesToDerivedA p))
    WalkingParallelPair.one

/-- Exactness of `(derivedI p, derivedJ (p + degI))` at `derivedA (p + degI)`. -/
theorem derived_exact_ij (p : κ) :
    Function.Exact (C.derivedI p).hom (C.derivedJ (p + degI)).hom := by
  intro y; obtain ⟨a, rfl⟩ := (C.i (p + degI)).hom.surjective_rangeRestrict y
  change (C.rangeProj (p + degI) ≫ C.derivedJ (p + degI)) a = 0 ↔
    ∃ x : C.derivedA p, (C.derivedI p) x = (C.rangeProj (p + degI)) a
  rw [rangeProj_comp_derivedJ, toPageHomology, ModuleCat.comp_apply, homologyπ_eq_zero_iff_exists_d,
    show (C.page.iCycles (p + degI + degJ)) ((C.page.liftCycles (C.j (p + degI)) _
      ((ComplexShape.up' _).next_eq' rfl) (j_comp_page_d C (p + degI))) a) = (C.j (p + degI)) a
      from congr($(C.page.liftCycles_i (C.j (p + degI)) _ ((ComplexShape.up' _).next_eq' rfl)
        (j_comp_page_d C (p + degI))) a)]
  have hidx : p + degI + degJ - (degK + degJ) = p + degI - degK := by abel
  refine ⟨fun ⟨e₀, he₀⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · let e₁ : C.E (p + degI - degK) := (eqToHom (congrArg C.E hidx)) e₀
    have he₁ : (C.kIn (p + degI) ≫ C.j (p + degI)) e₁ = (C.j (p + degI)) a := by
      rw [kIn_comp_j_eq_page_d]
      have happ := (congr($(eqToHom_comp_page_d C (t := p + degI + degJ) hidx.symm) e₁)).symm
      rw [ModuleCat.comp_apply] at happ
      have hinv : (eqToHom (congrArg C.E hidx.symm)) e₁ = e₀ := by
        dsimp [e₁]; rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]
      rw [hinv] at happ; exact happ.trans he₀
    obtain ⟨a₀, ha₀⟩ := (C.exact_ij p (a - (C.kIn (p + degI)) e₁)).mp
      (by rw [map_sub, sub_eq_zero]; exact he₁.symm)
    refine ⟨(C.rangeProj p) a₀, Subtype.ext ?_⟩
    change (C.i (p + degI)) ((C.i p) a₀) = (C.i (p + degI)) a
    rw [ha₀, map_sub, show (C.i (p + degI)) ((C.kIn (p + degI)) e₁) = 0
      from congr($(C.kIn_comp_i (p + degI)) e₁), sub_zero]
  · obtain ⟨a₀, rfl⟩ := (C.i p).hom.surjective_rangeRestrict x
    obtain ⟨e₁, he₁⟩ := (C.exact_kIn_i (p + degI) (a - (C.i p) a₀)).mp
      (by rw [map_sub, sub_eq_zero]; exact (congrArg Subtype.val hx).symm)
    refine ⟨(eqToHom (congrArg C.E hidx.symm)) e₁, ?_⟩
    have happ : (C.page.d (p + degI + degJ - (degK + degJ)) (p + degI + degJ))
        ((eqToHom (congrArg C.E hidx.symm)) e₁) = (C.kIn (p + degI) ≫ C.j (p + degI)) e₁ := by
      rw [kIn_comp_j_eq_page_d]
      exact congr($(eqToHom_comp_page_d C (t := p + degI + degJ) hidx.symm) e₁)
    rw [happ, ModuleCat.comp_apply, he₁, map_sub,
      show (C.j (p + degI)) ((C.i p) a₀) = 0 from congr($(C.i_comp_j p) a₀), sub_zero]

/-- Exactness of `(derivedJ p, derivedK (p + degJ))` at `page.homology (p + degJ)`. -/
theorem derived_exact_jk (p : κ) :
    Function.Exact (C.derivedJ p).hom (C.derivedK (p + degJ)).hom := by
  intro w; obtain ⟨z, rfl⟩ :=
    ((ModuleCat.epi_iff_surjective (C.page.homologyπ (p + degJ))).mp inferInstance) w
  have hkeq : (((C.derivedK (p + degJ)) ((C.page.homologyπ (p + degJ)) z))).1 =
      (eqToHom (congrArg C.A (k_shift_eq (p + degJ))))
        ((C.k (p + degJ)) ((C.page.iCycles (p + degJ)) z)) :=
    congrArg Subtype.val congr($(C.homologyπ_comp_derivedK (p + degJ)) z)
  refine ⟨fun hw ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hval : (((C.derivedK (p + degJ)) ((C.page.homologyπ (p + degJ)) z))).1 = 0 := by
      rw [hw]; rfl
    have hk0 := ((ModuleCat.mono_iff_injective (eqToHom (congrArg C.A
      (k_shift_eq (p + degJ))))).mp inferInstance) ((hkeq.symm.trans hval).trans (map_zero _).symm)
    obtain ⟨a, ha⟩ := (C.exact_jk p ((C.page.iCycles (p + degJ)) z)).mp hk0
    refine ⟨(C.rangeProj p) a, ?_⟩; change (C.rangeProj p ≫ C.derivedJ p) a = _
    rw [rangeProj_comp_derivedJ, toPageHomology, ModuleCat.comp_apply]
    exact congrArg _ (((ModuleCat.mono_iff_injective (C.page.iCycles (p + degJ))).mp inferInstance)
      ((congr($(C.page.liftCycles_i (C.j p) _ ((ComplexShape.up' _).next_eq' rfl)
        (j_comp_page_d C p)) a)).trans ha))
  · obtain ⟨a, rfl⟩ := (C.i p).hom.surjective_rangeRestrict x
    change (C.derivedK (p + degJ)) ((C.page.homologyπ (p + degJ)) z) = 0; rw [← hx]
    change (C.rangeProj p ≫ C.derivedJ p ≫ C.derivedK (p + degJ)) a = 0
    rw [rangeProj_comp_derivedJ_assoc, toPageHomology, assoc, homologyπ_comp_derivedK]
    apply Subtype.ext
    change ((C.page.liftCycles (C.j p) _ _ (j_comp_page_d C p) ≫ C.cyclesToDerivedA (p + degJ) ≫
      C.rangeIncl _) a) = 0
    rw [cyclesToDerivedA_comp_rangeIncl, C.page.liftCycles_i_assoc, j_comp_k_assoc, zero_comp]; rfl

/-- Exactness of `(derivedK p, derivedI (p + (degK - degI)))` at `derivedA (p + (degK - degI))`. -/
theorem derived_exact_ki (p : κ) :
    Function.Exact (C.derivedK p).hom (C.derivedI (p + (degK - degI))).hom := by
  let q := p + (degK - degI); have hqp : q + degI = p + degK := by dsimp [q]; abel
  intro y; refine ⟨fun hy ↦ ?_, ?_⟩
  · let a : C.A (p + degK) := (eqToHom (congrArg C.A hqp)) y.1
    have hia : (C.i (p + degK)) a = 0 := by
      have hy0 : (C.i (q + degI)) y.1 = 0 := congrArg Subtype.val hy
      have hcomm := congr($(C.eqToHom_comp_i hqp) y.1)
      change (C.i (p + degK)) a =
        (eqToHom (congrArg C.A (congrArg (· + degI) hqp))) ((C.i (q + degI)) y.1) at hcomm
      rw [hy0, map_zero] at hcomm; exact hcomm
    obtain ⟨e, he⟩ := (C.exact_ki p a).mp hia
    have hja : (C.j (p + degK)) a = 0 := by
      obtain ⟨a₀, ha₀⟩ := y.2
      have hjy : (C.j (q + degI)) y.1 = 0 := ha₀ ▸ congr($(C.i_comp_j q) a₀)
      have hcomm := congr($(C.eqToHom_comp_j hqp) y.1)
      change (C.j (p + degK)) a =
        (eqToHom (congrArg C.E (congrArg (· + degJ) hqp))) ((C.j (q + degI)) y.1) at hcomm
      rw [hjy, map_zero] at hcomm; exact hcomm
    have hde : (C.page.d p (p + (degK + degJ))) e = 0 := by
      rw [page_d_self, d]
      change (eqToHom (congrArg C.E (add_assoc p degK degJ))) ((C.j (p + degK)) ((C.k p) e)) = 0
      rw [he, hja, map_zero]
    obtain ⟨z, hz⟩ := exists_cycles_of_d_eq_zero C.page e hde
    refine ⟨(C.page.homologyπ p) z, Subtype.ext ?_⟩
    change ((C.page.homologyπ p ≫ C.derivedK p ≫ C.rangeIncl q) z) = y.1
    rw [homologyπ_comp_derivedK_assoc, cyclesToDerivedA_comp_rangeIncl]
    change (eqToHom (congrArg C.A hqp.symm)) ((C.k p) ((C.page.iCycles p) z)) = y.1
    rw [hz, he]; simp [a, ← ModuleCat.comp_apply]
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := ((ModuleCat.epi_iff_surjective (C.page.homologyπ p)).mp inferInstance) w
    apply Subtype.ext
    change ((C.page.homologyπ p ≫ C.derivedK p ≫ C.derivedI q ≫ C.rangeIncl (q + degI)) z) = 0
    rw [derivedI, assoc, rangeProj_comp_rangeIncl, homologyπ_comp_derivedK_assoc,
      cyclesToDerivedA_comp_rangeIncl_assoc, eqToHom_comp_i _ hqp.symm, k_comp_i_assoc,
      zero_comp, comp_zero]; rfl

/-- **Massey's derived exact couple**: `A' p = im(i p)`, `E' p = H_p(E, d)`. -/
@[simps, implicit_reducible] noncomputable def derived :
    ExactCouple.{v} R κ degI degJ (degK - degI) where
  A := C.derivedA; E p := C.page.homology p; i := C.derivedI; j := C.derivedJ; k := C.derivedK
  exact_ij := C.derived_exact_ij; exact_jk := C.derived_exact_jk; exact_ki := C.derived_exact_ki

/-- Explicit module-quotient presentation `C.derived.E p ≅ ker(d) / im(d)`. -/
noncomputable def derivedEQuotientIso (p : κ) :
    C.derived.E p ≅ (C.page.sc p).moduleCatLeftHomologyData.H := (C.page.sc p).moduleCatHomologyIso

/-- Map on `derivedA` induced by a morphism of exact couples. -/
def derivedMapA {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂) (p : κ) :
    C₁.derivedA p ⟶ C₂.derivedA p := ModuleCat.ofHom <|
    (C₁.rangeIncl p ≫ f.fA (p + degI)).hom.codRestrict (LinearMap.range (C₂.i p).hom) <| by
      rintro ⟨_, a, rfl⟩; exact ⟨(f.fA p) a, congr($(f.comm_i p) a).symm⟩

/-- Compatibility of `derivedMapA f` with `rangeIncl`. -/
@[reassoc (attr := simp)] theorem derivedMapA_comp_rangeIncl
    {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂) (p : κ) :
    derivedMapA f p ≫ C₂.rangeIncl p = C₁.rangeIncl p ≫ f.fA (p + degI) := rfl

/-- Compatibility of `derivedMapA f` with `rangeProj`. -/
@[reassoc (attr := simp)] theorem rangeProj_comp_derivedMapA
    {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂) (p : κ) :
    C₁.rangeProj p ≫ derivedMapA f p = f.fA p ≫ C₂.rangeProj p := by
  rw [← cancel_mono (C₂.rangeIncl p), assoc, assoc, derivedMapA_comp_rangeIncl,
    rangeProj_comp_rangeIncl_assoc, rangeProj_comp_rangeIncl, f.comm_i]

/-- Functoriality of Massey's derived exact couple via `HomologicalComplex.homologyMap`. -/
@[simps] noncomputable def derivedMap {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂) :
    C₁.derived ⟶ C₂.derived where
  fA := derivedMapA f; fE p := HomologicalComplex.homologyMap (pageMap f) p
  comm_i p := by
    dsimp [derived, derivedI]
    rw [assoc, rangeProj_comp_derivedMapA, ← derivedMapA_comp_rangeIncl_assoc]
  comm_j p := by
    have hcyc : C₁.page.liftCycles (C₁.j p) (p + degJ + (degK + degJ))
          ((ComplexShape.up' _).next_eq' rfl) (j_comp_page_d C₁ p) ≫
          HomologicalComplex.cyclesMap (pageMap f) (p + degJ) =
        f.fA p ≫ C₂.page.liftCycles (C₂.j p) (p + degJ + (degK + degJ))
          ((ComplexShape.up' _).next_eq' rfl) (j_comp_page_d C₂ p) := by
      rw [← cancel_mono (C₂.page.iCycles (p + degJ)), assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.liftCycles_i_assoc, assoc, HomologicalComplex.liftCycles_i,
        pageMap_f, f.comm_j]
    dsimp [derived]; rw [← cancel_epi (C₁.rangeProj p), rangeProj_comp_derivedJ_assoc,
      rangeProj_comp_derivedMapA_assoc, rangeProj_comp_derivedJ, toPageHomology, toPageHomology,
      assoc, HomologicalComplex.homologyπ_naturality, reassoc_of% hcyc]
  comm_k p := by
    dsimp [derived]
    rw [← cancel_epi (C₁.page.homologyπ p), ← cancel_mono (C₂.rangeIncl (p + (degK - degI))),
      homologyπ_comp_derivedK_assoc, assoc, derivedMapA_comp_rangeIncl,
      cyclesToDerivedA_comp_rangeIncl_assoc, HomologicalComplex.homologyπ_naturality_assoc,
      assoc, assoc, homologyπ_comp_derivedK_assoc, cyclesToDerivedA_comp_rangeIncl,
      ← eqToHom_naturality f.fA (k_shift_eq p), reassoc_of% (f.comm_k p)]
    have hc := HomologicalComplex.cyclesMap_i (pageMap f) p
    rw [pageMap_f] at hc; rw [reassoc_of% hc]

/-- Functoriality of `derivedMap` on the identity morphism. -/
@[simp] theorem derivedMap_id : derivedMap (𝟙 C) = 𝟙 C.derived := by
  refine hom_ext (fun p ↦ ?_) (fun p ↦ by simp)
  rw [← cancel_mono (C.rangeIncl p), id_fA, id_comp, derivedMap_fA,
    derivedMapA_comp_rangeIncl, id_fA, comp_id]

/-- Functoriality of `derivedMap` on compositions. -/
@[reassoc, simp] theorem derivedMap_comp {C₁ C₂ C₃ : ExactCouple.{v} R κ degI degJ degK}
    (f : C₁ ⟶ C₂) (g : C₂ ⟶ C₃) : derivedMap (f ≫ g) = derivedMap f ≫ derivedMap g := by
  refine hom_ext (fun p ↦ ?_) (fun p ↦ by simp [HomologicalComplex.homologyMap_comp])
  rw [← cancel_mono (C₃.rangeIncl p), comp_fA, assoc, derivedMap_fA, derivedMap_fA,
    derivedMap_fA, derivedMapA_comp_rangeIncl, derivedMapA_comp_rangeIncl,
    derivedMapA_comp_rangeIncl_assoc, comp_fA]

variable (R κ degI degJ degK) in
/-- Functor sending an exact couple to its derived exact couple. -/
@[simps] noncomputable def derivedFunctor :
    ExactCouple.{v} R κ degI degJ degK ⥤ ExactCouple.{v} R κ degI degJ (degK - degI) where
  obj := derived; map := derivedMap

/-! ### 3. Iterated derived couples and the exact-couple spectral sequence -/
/-- Reindexing the `k`-shift of an exact couple along `degK = degK'`. -/
@[simps A E i j, implicit_reducible]
def castDegK {degK' : κ} (h : degK = degK') : ExactCouple.{v} R κ degI degJ degK' where
  A := C.A; E := C.E; i := C.i; j := C.j
  k p := C.k p ≫ eqToHom (congrArg (fun t ↦ C.A (p + t)) h); exact_ij := C.exact_ij
  exact_jk p := by subst h; simpa using C.exact_jk p
  exact_ki p := by subst h; simpa using C.exact_ki p

/-- Reindexing along `rfl` is the identity on exact couples. -/
@[simp] theorem castDegK_rfl : C.castDegK rfl = C := by cases C; simp [castDegK]

/-- Functoriality of `castDegK` on morphisms of exact couples. -/
@[simps] def castDegKMap {degK' : κ} (h : degK = degK')
    {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂) :
    C₁.castDegK h ⟶ C₂.castDegK h where
  fA := f.fA; fE := f.fE; comm_i p := f.comm_i p; comm_j p := f.comm_j p
  comm_k p := by subst h; dsimp [castDegK]; rw [comp_id, comp_id, f.comm_k]

/-- Canonical homology isomorphism between `(C.castDegK h).page` and `C.page`. -/
noncomputable def castDegKHomologyIso (C : ExactCouple.{v} R κ degI degJ degK) {degK' : κ}
    (h : degK = degK') (p : κ) : (C.castDegK h).page.homology p ≅ C.page.homology p :=
  match degK', h with
  | _, rfl => HomologicalComplex.homologyMapIso (eqToIso (congrArg page C.castDegK_rfl)) p

/-- Naturality of `castDegKHomologyIso` with respect to morphisms of exact couples. -/
@[reassoc] theorem homologyMap_castDegK_comm {degK' : κ} (h : degK = degK')
    {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂) (p : κ) :
    HomologicalComplex.homologyMap (pageMap (castDegKMap h f)) p ≫
        (C₂.castDegKHomologyIso h p).hom =
      (C₁.castDegKHomologyIso h p).hom ≫ HomologicalComplex.homologyMap (pageMap f) p := by
  subst h; dsimp [castDegKHomologyIso]
  rw [HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  refine congrArg (fun g ↦ HomologicalComplex.homologyMap g p) ?_
  ext q; simp only [HomologicalComplex.comp_f, pageMap_f, castDegKMap_fE, eqToIso.hom,
    HomologicalComplex.eqToHom_f, eqToHom_refl, comp_id, id_comp]

/-- The `n`-th iterated derived exact couple, with `k`-degree shift `degK - n • degI`. -/
@[implicit_reducible] noncomputable def iteratedDerived (C : ExactCouple.{v} R κ degI degJ degK) :
    ∀ n : ℕ, ExactCouple.{v} R κ degI degJ (degK - n • degI)
  | 0 => castDegK C (by simp)
  | m + 1 => castDegK (derived (iteratedDerived C m)) (by rw [succ_nsmul, sub_sub])

/-- The `E`-page of the `0`-th iterated derived couple is `C.E`. -/
@[simp] theorem iteratedDerived_zero_E (p : κ) : (C.iteratedDerived 0).E p = C.E p := rfl

/-- The `E`-page of the `(n + 1)`-st iterated derived couple is the homology of the `n`-th. -/
@[simp] theorem iteratedDerived_succ_E (n : ℕ) (p : κ) :
    (C.iteratedDerived (n + 1)).E p = (C.iteratedDerived n).page.homology p := rfl

/-- Induced morphism on the `n`-th iterated derived exact couple. -/
noncomputable def iteratedDerivedMap {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂) :
    ∀ n : ℕ, C₁.iteratedDerived n ⟶ C₂.iteratedDerived n
  | 0 => castDegKMap (by simp) f
  | m + 1 => castDegKMap (by rw [succ_nsmul, sub_sub]) (derivedMap (iteratedDerivedMap f m))

/-- On the `0`-th iterate, the `E`-component of `iteratedDerivedMap f` is `f.fE`. -/
@[simp] theorem iteratedDerivedMap_zero_fE {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK}
    (f : C₁ ⟶ C₂) (p : κ) : (iteratedDerivedMap f 0).fE p = f.fE p := by simp [iteratedDerivedMap]

/-- On the `(n + 1)`-st iterate, the `E`-component of `iteratedDerivedMap f` is the induced
homology map of the `n`-th iterate. -/
@[simp] theorem iteratedDerivedMap_succ_fE {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK}
    (f : C₁ ⟶ C₂) (n : ℕ) (p : κ) : (iteratedDerivedMap f (n + 1)).fE p =
      HomologicalComplex.homologyMap (pageMap (iteratedDerivedMap f n)) p := by
  simp [iteratedDerivedMap]

/-- Functoriality of `iteratedDerivedMap` on the identity morphism. -/
@[simp] theorem iteratedDerivedMap_id (n : ℕ) :
    iteratedDerivedMap (𝟙 C) n = 𝟙 (C.iteratedDerived n) := by
  induction n with
  | zero => dsimp [iteratedDerived, iteratedDerivedMap]; apply hom_ext <;> intro p <;> rfl
  | succ n ih =>
    dsimp [iteratedDerived, iteratedDerivedMap]; rw [ih, derivedMap_id]
    apply hom_ext <;> intro p <;> rfl

/-- Functoriality of `iteratedDerivedMap` on compositions. -/
@[reassoc, simp] theorem iteratedDerivedMap_comp {C₁ C₂ C₃ : ExactCouple.{v} R κ degI degJ degK}
    (f : C₁ ⟶ C₂) (g : C₂ ⟶ C₃) (n : ℕ) :
    iteratedDerivedMap (f ≫ g) n = iteratedDerivedMap f n ≫ iteratedDerivedMap g n := by
  induction n with
  | zero => dsimp [iteratedDerived, iteratedDerivedMap]; apply hom_ext <;> intro p <;> rfl
  | succ n ih =>
    dsimp [iteratedDerived, iteratedDerivedMap]; rw [ih, derivedMap_comp]
    apply hom_ext <;> intro p <;> rfl

/-- Canonical isomorphism between `E`-pages of `iteratedDerived` across `m = m'`. -/
noncomputable def iteratedDerivedEIso {m m' : ℕ} (h : m = m') (p : κ) :
    (C.iteratedDerived m).E p ≅ (C.iteratedDerived m').E p := eqToIso (by subst h; rfl)

private lemma iteratedDerivedMap_fE_comm {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK} (f : C₁ ⟶ C₂)
    {m m' : ℕ} (h : m = m') (p : κ) :
    (iteratedDerivedMap f m).fE p ≫ (C₂.iteratedDerivedEIso h p).hom =
      (C₁.iteratedDerivedEIso h p).hom ≫ (iteratedDerivedMap f m').fE p := by
  subst h; simp [iteratedDerivedEIso]

/-- Equality between `ℕ`-scalar and `ℤ`-scalar degree shifts for `1 ≤ r`. -/
lemma nsmul_toNat_eq_zsmul {r : ℤ} (hr : 1 ≤ r) :
    degK - (r - 1).toNat • degI = degK - (r - 1) • degI := by
  rw [← natCast_zsmul, Int.toNat_of_nonneg (sub_nonneg.mpr hr)]

/-- The `(r - 1)`-th derived couple indexed by integer page number `r ≥ 1`. -/
@[implicit_reducible] noncomputable def pageCouple (r : ℤ) (hr : 1 ≤ r := by lia) :
    ExactCouple.{v} R κ degI degJ (degK - (r - 1) • degI) :=
  (C.iteratedDerived (r - 1).toNat).castDegK (nsmul_toNat_eq_zsmul hr)

/-- **The spectral sequence of an exact couple**, starting at page `1`. -/
@[simps page] noncomputable def toSpectralSequence : SpectralSequence (ModuleCat.{v} R)
    (fun r ↦ ComplexShape.up' (degK - (r - 1) • degI + degJ)) 1 where
  page r hr := (C.pageCouple r hr).page
  iso r r' p hrr' hr :=
    (C.iteratedDerived (r - 1).toNat).castDegKHomologyIso (nsmul_toNat_eq_zsmul hr) p ≪≫
      iteratedDerivedEIso C (by lia : (r - 1).toNat + 1 = (r' - 1).toNat) p

/-- The page-`r` object of `C.toSpectralSequence` at index `p` is the `(r - 1)`-th derived `E`. -/
@[simp] theorem toSpectralSequence_page_X (r : ℤ) (hr : 1 ≤ r) (p : κ) :
    ((C.toSpectralSequence).page r hr).X p = (C.iteratedDerived (r - 1).toNat).E p := rfl

/-- Identification of the `E₁`-page of `C.toSpectralSequence` with `C.E`. -/
theorem toSpectralSequence_firstPage_X (p : κ) :
    ((C.toSpectralSequence).page 1 le_rfl).X p = C.E p := rfl

/-- Induced morphism of spectral sequences from a morphism of exact couples. -/
@[simps] noncomputable def toSpectralSequenceMap {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK}
    (f : C₁ ⟶ C₂) : C₁.toSpectralSequence ⟶ C₂.toSpectralSequence where
  hom r hr := pageMap (castDegKMap (nsmul_toNat_eq_zsmul hr) (iteratedDerivedMap f (r - 1).toNat))
  comm r r' p hrr' hr := by
    dsimp [toSpectralSequence]; rw [assoc, homologyMap_castDegK_comm_assoc]
    have hstep := iteratedDerivedMap_fE_comm f (by lia : (r - 1).toNat + 1 = (r' - 1).toNat) p
    rw [iteratedDerivedMap_succ_fE] at hstep; rw [hstep]; rfl

variable (R κ degI degJ degK) in
/-- Functorial assignment `ExactCouple ⥤ SpectralSequence` starting at page `1`. -/
@[simps] noncomputable def toSpectralSequenceFunctor : ExactCouple.{v} R κ degI degJ degK ⥤
    SpectralSequence (ModuleCat.{v} R)
      (fun r ↦ ComplexShape.up' (degK - (r - 1) • degI + degJ)) 1 where
  obj := toSpectralSequence; map := toSpectralSequenceMap
  map_id _ := by ext r hr p; simp [toSpectralSequenceMap]
  map_comp f g := by ext r hr p; dsimp [toSpectralSequenceMap]; rw [iteratedDerivedMap_comp]; rfl
end CoupleAPI
section Bigraded
variable (R : Type u) [Ring R]
/-- Bigraded **homological exact couple** (`degI = (1, -1)`, `degJ = (0, 0)`, `degK = (-1, 0)`). -/
abbrev HomologicalExactCouple := ExactCouple.{v} R (ℤ × ℤ) (1, -1) (0, 0) (-1, 0)

/-- Bigraded **cohomological exact couple** (`degI = (-1, 1)`, `degJ = (0, 0)`, `degK = (1, 0)`). -/
abbrev CohomologicalExactCouple := ExactCouple.{v} R (ℤ × ℤ) (-1, 1) (0, 0) (1, 0)
variable {R}
/-- Compatibility of complex shapes for bigraded homological exact couples. -/
lemma homological_rel_iff (r : ℤ) (pq pq' : ℤ × ℤ) :
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel pq pq' ↔
      (ComplexShape.up' ((-1, 0) - (r + 0 - 1) • (1, -1) + (0, 0) : ℤ × ℤ)).Rel pq pq' := by
  obtain ⟨p, q⟩ := pq; obtain ⟨p', q'⟩ := pq'
  simp only [ComplexShape.up', Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq]; lia

/-- Compatibility of complex shapes for bigraded cohomological exact couples. -/
lemma cohomological_rel_iff (r : ℤ) (pq pq' : ℤ × ℤ) :
    (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel pq pq' ↔
      (ComplexShape.up' ((1, 0) - (r + 0 - 1) • (-1, 1) + (0, 0) : ℤ × ℤ)).Rel pq pq' := by
  obtain ⟨p, q⟩ := pq; obtain ⟨p', q'⟩ := pq'
  simp only [ComplexShape.up', Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq]; lia

/-- Spectral sequence with differentials `(-r, r - 1)` of a bigraded homological exact couple. -/
noncomputable def toHomologicalSpectralSequence (C : HomologicalExactCouple.{v} R) :
    SpectralSequence (ModuleCat.{v} R) (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 :=
  C.toSpectralSequence.reindex 0 (Equiv.refl (ℤ × ℤ)) homological_rel_iff (by lia)

/-- The `E^1`-page object of `C.toHomologicalSpectralSequence` at `pq` is `C.E pq`. -/
@[simp] theorem toHomologicalSpectralSequence_firstPage_X (C : HomologicalExactCouple.{v} R)
    (pq : ℤ × ℤ) : ((C.toHomologicalSpectralSequence).page 1 le_rfl).X pq = C.E pq := rfl

/-- Identification of page `r` of `C.toHomologicalSpectralSequence` with `iteratedDerived`. -/
noncomputable def toHomologicalSpectralSequencePageXIso (C : HomologicalExactCouple.{v} R)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    ((C.toHomologicalSpectralSequence).page r hr).X pq ≅ (C.iteratedDerived (r - 1).toNat).E pq :=
  SpectralSequence.reindexPageXIso 0 (Equiv.refl (ℤ × ℤ)) homological_rel_iff (by lia)
    C.toSpectralSequence r r hr (add_zero r) pq pq rfl

variable (R) in
/-- Functor sending a bigraded homological exact couple to its homological spectral sequence. -/
noncomputable def toHomologicalSpectralSequenceFunctor : HomologicalExactCouple.{v} R ⥤
    SpectralSequence (ModuleCat.{v} R) (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 :=
  toSpectralSequenceFunctor R (ℤ × ℤ) (1, -1) (0, 0) (-1, 0) ⋙
    SpectralSequence.reindexFunctor (ModuleCat.{v} R)
      (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 0 (Equiv.refl (ℤ × ℤ))
      homological_rel_iff (by lia)

/-- Cohomological spectral sequence (`CohomologicalSpectralSequence (ModuleCat.{v} R) 1`) of `C`. -/
noncomputable def toCohomologicalSpectralSequence (C : CohomologicalExactCouple.{v} R) :
    CohomologicalSpectralSequence (ModuleCat.{v} R) 1 :=
  C.toSpectralSequence.reindex 0 (Equiv.refl (ℤ × ℤ)) cohomological_rel_iff (by lia)

/-- The `E_1`-page object of `C.toCohomologicalSpectralSequence` at `pq` is `C.E pq`. -/
@[simp] theorem toCohomologicalSpectralSequence_firstPage_X (C : CohomologicalExactCouple.{v} R)
    (pq : ℤ × ℤ) : ((C.toCohomologicalSpectralSequence).page 1 le_rfl).X pq = C.E pq := rfl

/-- Identification of page `r` of `C.toCohomologicalSpectralSequence` with `iteratedDerived`. -/
noncomputable def toCohomologicalSpectralSequencePageXIso (C : CohomologicalExactCouple.{v} R)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    ((C.toCohomologicalSpectralSequence).page r hr).X pq ≅ (C.iteratedDerived (r - 1).toNat).E pq :=
  SpectralSequence.reindexPageXIso 0 (Equiv.refl (ℤ × ℤ)) cohomological_rel_iff (by lia)
    C.toSpectralSequence r r hr (add_zero r) pq pq rfl

variable (R) in
/-- Functor sending a bigraded cohomological exact couple to `CohomologicalSpectralSequence`. -/
noncomputable def toCohomologicalSpectralSequenceFunctor :
    CohomologicalExactCouple.{v} R ⥤ CohomologicalSpectralSequence (ModuleCat.{v} R) 1 :=
  toSpectralSequenceFunctor R (ℤ × ℤ) (-1, 1) (0, 0) (1, 0) ⋙
    SpectralSequence.reindexFunctor (ModuleCat.{v} R)
      (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 0 (Equiv.refl (ℤ × ℤ))
      cohomological_rel_iff (by lia)
end Bigraded
end ExactCouple

/-! ### 4. Collapse from page `r₁`, lacunary criteria, and single-step abutment -/
namespace SpectralSequence
section Collapse
variable {C κ : Type*} [Category* C] [Abelian C] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
/-- `E` **collapses from page `r₁`** (`r₀ ≤ r₁`) if all differentials on pages `r ≥ r₁` vanish. -/
def IsCollapsedFrom (E : SpectralSequence C c r₀) (r₁ : ℤ) (hr₀ : r₀ ≤ r₁ := by lia) : Prop :=
  ∀ (r : ℤ) (hr : r₁ ≤ r) (pq pq' : κ), (E.page r (hr₀.trans hr)).d pq pq' = 0

/-- Definitional unfolding of `IsCollapsedFrom`. -/
theorem isCollapsedFrom_def (E : SpectralSequence C c r₀) (r₁ : ℤ) (hr₀ : r₀ ≤ r₁) :
    E.IsCollapsedFrom r₁ hr₀ =
      ∀ (r : ℤ) (hr : r₁ ≤ r) (pq pq' : κ), (E.page r (hr₀.trans hr)).d pq pq' = 0 := rfl

/-- Characterization of `IsCollapsedFrom` as vanishing of all differentials on pages `r ≥ r₁`. -/
@[simp, grind =] theorem isCollapsedFrom_iff {E : SpectralSequence C c r₀} {r₁ : ℤ}
    {hr₀ : r₀ ≤ r₁} : E.IsCollapsedFrom r₁ hr₀ ↔
      ∀ (r : ℤ) (hr : r₁ ≤ r) (pq pq' : κ), (E.page r (hr₀.trans hr)).d pq pq' = 0 := Iff.rfl

/-- Collapse at page `r₁` implies collapse at any later page `r₂ ≥ r₁`. -/
theorem IsCollapsedFrom.mono {E : SpectralSequence C c r₀} {r₁ r₂ : ℤ} {hr₀ : r₀ ≤ r₁}
    (h : E.IsCollapsedFrom r₁ hr₀) (hr₁₂ : r₁ ≤ r₂) : E.IsCollapsedFrom r₂ (hr₀.trans hr₁₂) :=
  fun r hr pq pq' ↦ h r (hr₁₂.trans hr) pq pq'

/-- **Page survival under collapse**: canonical isomorphism `E_{r'} ≅ E_{r₁}` for `r' ≥ r₁`. -/
noncomputable def IsCollapsedFrom.pageXIso {E : SpectralSequence C c r₀} {r₁ : ℤ} {hr₀ : r₀ ≤ r₁}
    (h : E.IsCollapsedFrom r₁ hr₀) (pq : κ) (r' : ℤ) (hrr' : r₁ ≤ r') :
    (E.page r' (hr₀.trans hrr')).X pq ≅ (E.page r₁ hr₀).X pq := Int.leInduction
    (motive := fun r' hrr' ↦ (E.page r' (hr₀.trans hrr')).X pq ≅ (E.page r₁ hr₀).X pq)
    (Iso.refl _) (fun s hrs e ↦ (E.iso s (s + 1) pq rfl (hr₀.trans hrs)).symm ≪≫
      ((E.page s (hr₀.trans hrs)).isoHomologyπ _ pq rfl (h s hrs _ pq)).symm ≪≫
      (E.page s (hr₀.trans hrs)).iCyclesIso pq _ rfl (h s hrs pq _) ≪≫ e) r' hrr'

/-- At the starting collapse page `r₁`, `IsCollapsedFrom.pageXIso` is the identity isomorphism. -/
@[simp] theorem IsCollapsedFrom.pageXIso_self {E : SpectralSequence C c r₀} {r₁ : ℤ} {hr₀ : r₀ ≤ r₁}
    (h : E.IsCollapsedFrom r₁ hr₀) (pq : κ) : h.pageXIso pq r₁ le_rfl = Iso.refl _ :=
  Int.leInduction_base _ _

/-- Transfer of `IsCollapsedFrom` across a levelwise isomorphism of spectral sequences on `r₁`. -/
theorem IsCollapsedFrom.of_iso {E E' : SpectralSequence C c r₀} (f : E ⟶ E') {r₁ : ℤ}
    (hr₀ : r₀ ≤ r₁) (hf : ∀ pq, IsIso ((f.hom r₁ hr₀).f pq))
    (hE : E.IsCollapsedFrom r₁ hr₀) : E'.IsCollapsedFrom r₁ hr₀ := fun r hr pq pq' ↦ by
  have := Hom.isIso_hom_f_of_le f r₁ hr₀ hf r hr pq
  rw [← cancel_epi ((f.hom r (hr₀.trans hr)).f pq), HomologicalComplex.Hom.comm,
    hE r hr pq pq', zero_comp, comp_zero]

private lemma isCollapsedFrom_of_rel_isZero {E : SpectralSequence C c r₀} {r₁ : ℤ} (hr₀ : r₀ ≤ r₁)
    (hz : ∀ r, r₁ ≤ r → ∀ pq pq', (c r).Rel pq pq' →
      IsZero ((E.page r₁ hr₀).X pq) ∨ IsZero ((E.page r₁ hr₀).X pq')) :
    E.IsCollapsedFrom r₁ hr₀ := fun r hr pq pq' ↦ by
  by_cases hrel : (c r).Rel pq pq'
  · exact E.page_d_eq_zero_of_le hr₀ (hz r hr pq pq' hrel) r hr
  · exact (E.page r (hr₀.trans hr)).shape pq pq' hrel
end Collapse
section CohomologicalCollapse
variable {C : Type*} [Category* C] [Abelian C] {r₀ : ℤ}
/-- **Single-column collapse**: concentration in column `p₀` at `r₁ ≥ 1` forces collapse. -/
theorem isCollapsedFrom_of_single_column (E : CohomologicalSpectralSequence C r₀) {r₁ p₀ : ℤ}
    (hr₀ : r₀ ≤ r₁) (hr₁ : 1 ≤ r₁) (hcol : ∀ p q : ℤ, p ≠ p₀ → IsZero ((E.page r₁ hr₀).X (p, q))) :
    E.IsCollapsedFrom r₁ hr₀ := isCollapsedFrom_of_rel_isZero hr₀ fun r hr pq pq' hrel ↦ by
    have h1 : pq.1 + r = pq'.1 := congrArg (·.1) hrel
    exact (by omega : pq.1 ≠ p₀ ∨ pq'.1 ≠ p₀).imp (hcol pq.1 pq.2) (hcol pq'.1 pq'.2)

/-- **Single-row collapse**: concentration in row `q₀` at `r₁ ≥ 2` forces collapse. -/
theorem isCollapsedFrom_of_single_row (E : CohomologicalSpectralSequence C r₀) {r₁ q₀ : ℤ}
    (hr₀ : r₀ ≤ r₁) (hr₂ : 2 ≤ r₁) (hrow : ∀ p q : ℤ, q ≠ q₀ → IsZero ((E.page r₁ hr₀).X (p, q))) :
    E.IsCollapsedFrom r₁ hr₀ := isCollapsedFrom_of_rel_isZero hr₀ fun r hr pq pq' hrel ↦ by
    have h2 : pq.2 + (1 - r) = pq'.2 := congrArg (·.2) hrel
    exact (by omega : pq.2 ≠ q₀ ∨ pq'.2 ≠ q₀).imp (hrow pq.1 pq.2) (hrow pq'.1 pq'.2)

/-- **Even-total-degree parity collapse**: odd-total-degree vanishing on `r₁` forces collapse. -/
theorem isCollapsedFrom_of_odd_total_isZero (E : CohomologicalSpectralSequence C r₀) {r₁ : ℤ}
    (hr₀ : r₀ ≤ r₁) (hodd : ∀ p q : ℤ, Odd (p + q) → IsZero ((E.page r₁ hr₀).X (p, q))) :
    E.IsCollapsedFrom r₁ hr₀ := isCollapsedFrom_of_rel_isZero hr₀ fun r _ pq pq' hrel ↦ by
    have h1 : pq.1 + r = pq'.1 := congrArg (·.1) hrel
    have h2 : pq.2 + (1 - r) = pq'.2 := congrArg (·.2) hrel
    have hsum : pq'.1 + pq'.2 = (pq.1 + pq.2) + 1 := by omega
    exact (Int.even_or_odd (pq.1 + pq.2)).elim
      (fun hev ↦ Or.inr (hodd pq'.1 pq'.2 (hsum ▸ hev.add_one)))
      (fun hod ↦ Or.inl (hodd pq.1 pq.2 hod))
end CohomologicalCollapse
end SpectralSequence
namespace Abelian.SpectralObject
variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)
/-- **Single-step abutment isomorphism** `X.EInfty q₀ n ≅ X.abutment n` when `X.EInfty q n = 0`
for all `q ∈ [a, b) \ {q₀}` between vanishing `a ≤ q₀` and exhausting `b > q₀`. -/
noncomputable def singleStepAbutmentIso {a b q₀ n : ℤ} (haq₀ : a ≤ q₀) (hq₀b : q₀ < b)
    (ha : IsZero (X.abutmentFiltration a n)) (hb : IsIso (X.abutmentFiltrationι b n))
    (hE : ∀ q : ℤ, a ≤ q → q < b → q ≠ q₀ → IsZero (X.EInfty q n)) :
    X.EInfty q₀ n ≅ X.abutment n := by
  have hz_q₀ : IsZero (X.abutmentFiltration q₀ n) := by
    refine (Int.leInduction (motive := fun q _ ↦ q ≤ q₀ → IsZero (X.abutmentFiltration q n))
      (fun _ ↦ ha) (fun q haq ih _ ↦ ?_) q₀ haq₀) le_rfl
    have : Mono (X.abutmentFiltrationMap q n) := mono_of_mono_fac (X.abutmentFiltrationMap_ι q n)
    have : Epi (X.abutmentFiltrationMap q n) := Preadditive.epi_of_isZero_cokernel _
      (IsZero.of_iso (hE q haq (by omega) (by omega)) (X.EInftyIsoCokernel q n).symm)
    have := isIso_of_mono_of_epi (X.abutmentFiltrationMap q n)
    exact IsZero.of_iso (ih (by omega)) (asIso (X.abutmentFiltrationMap q n)).symm
  have hiso_q₀ : IsIso (X.abutmentFiltrationι (q₀ + 1) n) := by
    refine (Int.leInductionDown (motive := fun q _ ↦ q₀ + 1 ≤ q → IsIso (X.abutmentFiltrationι q n))
      (fun _ ↦ hb) (fun q _ ih _ ↦ ?_) (q₀ + 1) (by omega)) le_rfl
    have : Mono (X.abutmentFiltrationMap (q - 1) n) :=
      mono_of_mono_fac (X.abutmentFiltrationMap_ι (q - 1) n)
    have : Epi (X.abutmentFiltrationMap (q - 1) n) := Preadditive.epi_of_isZero_cokernel _
      (IsZero.of_iso (hE (q - 1) (by omega) (by omega) (by omega))
        (X.EInftyIsoCokernel (q - 1) n).symm)
    have := isIso_of_mono_of_epi (X.abutmentFiltrationMap (q - 1) n)
    have : IsIso (X.abutmentFiltrationι (q - 1 + 1) n) := (sub_add_cancel q 1).symm ▸ ih (by omega)
    rw [← X.abutmentFiltrationMap_ι (q - 1) n]; exact IsIso.comp_isIso
  exact X.EInftyIsoCokernel q₀ n ≪≫ cokernelIsoOfEq (hz_q₀.eq_of_src _ _) ≪≫
    cokernelZeroIsoTarget ≪≫ asIso (X.abutmentFiltrationι (q₀ + 1) n)
end Abelian.SpectralObject

/-! ### 5. First-quadrant edge morphisms and the five-term exact sequence -/
namespace SpectralSequence
section FirstQuadrantEdge
variable {C : Type*} [Category* C] [Abelian C] (E : CohomologicalSpectralSequence C 2)
private lemma exact_comp_mono_right {X₁ X₂ X₃ Y : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) (ι : X₃ ⟶ Y) [Mono ι] :
    (ShortComplex.mk f (g ≫ ι) (by rw [reassoc_of% hfg, zero_comp])).Exact := by
  let φ : ShortComplex.mk f g hfg ⟶
      ShortComplex.mk f (g ≫ ι) (by rw [reassoc_of% hfg, zero_comp]) :=
    { τ₁ := 𝟙 X₁, τ₂ := 𝟙 X₂, τ₃ := ι }
  have : Epi φ.τ₁ := by dsimp [φ]; infer_instance
  have : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
  have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hS

private lemma exact_epi_comp_left {W X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) (π : W ⟶ X₁) [Epi π] :
    (ShortComplex.mk (π ≫ f) g (by rw [assoc, hfg, comp_zero])).Exact := by
  let φ : ShortComplex.mk (π ≫ f) g (by rw [assoc, hfg, comp_zero]) ⟶ ShortComplex.mk f g hfg :=
    { τ₁ := π, τ₂ := 𝟙 X₂, τ₃ := 𝟙 X₃ }
  have : Epi φ.τ₁ := by dsimp [φ]; infer_instance
  have : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
  have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hS

/-- Vanishing of differential neighbours of `pq` on pages `≥ r₀'` under first-quadrant `E₂`. -/
lemma isZero_neighbour_of_firstQuadrant
    (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    {r₀' : ℤ} (hr₀' : 2 ≤ r₀') {pq : ℤ × ℤ} (hp : pq.1 < r₀') (hq : pq.2 + 2 ≤ r₀')
    (s : ℤ) (hrs : r₀' ≤ s) (pq' : ℤ × ℤ)
    (hrel : (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq' pq) :
    IsZero ((E.page r₀' hr₀').X pq') := by
  rcases hrel with hrel | hrel <;> dsimp [ComplexShape.up'] at hrel
  · have h2 : pq.2 + (1 - s) = pq'.2 := congrArg (·.2) hrel
    exact E.isZero_page_X_of_le le_rfl (hFQ pq'.1 pq'.2 (Or.inr (by omega))) r₀' hr₀'
  · have h1 : pq'.1 + s = pq.1 := congrArg (·.1) hrel
    exact E.isZero_page_X_of_le le_rfl (hFQ pq'.1 pq'.2 (Or.inl (by omega))) r₀' hr₀'

/-- Outgoing differentials from `(p, 0)` vanish on every page `r ≥ 2` under first-quadrant `E₂`. -/
lemma page_d_from_base_eq_zero (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    (p r : ℤ) (hr : 2 ≤ r) (pq' : ℤ × ℤ) : (E.page r hr).d (p, 0) pq' = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel (p, 0) pq'
  · have h2 : 0 + (1 - r) = pq'.2 := congrArg (·.2) hrel
    exact E.page_d_eq_zero_of_le le_rfl (Or.inr (hFQ pq'.1 pq'.2 (Or.inr (by omega)))) r hr
  · exact (E.page r hr).shape (p, 0) pq' hrel

/-- Incoming differentials into `(0, q)` vanish on every page `r ≥ 2` under first-quadrant `E₂`. -/
lemma page_d_to_fiber_eq_zero (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    (q r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) : (E.page r hr).d pq (0, q) = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel pq (0, q)
  · have h1 : pq.1 + r = 0 := congrArg (·.1) hrel
    exact E.page_d_eq_zero_of_le le_rfl (Or.inl (hFQ pq.1 pq.2 (Or.inl (by omega)))) r hr
  · exact (E.page r hr).shape pq (0, q) hrel

/-- **Horizontal edge quotient step** `E_r^{p, 0} ⟶ E_{r + 1}^{p, 0}` (`r ≥ 2`). -/
noncomputable def edgeBaseStep (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    (p r : ℤ) (hr : 2 ≤ r := by lia) :
    (E.page r hr).X (p, 0) ⟶ (E.page (r + 1) (by lia)).X (p, 0) := (E.page r hr).pOpcycles (p, 0) ≫
    ((E.page r hr).isoHomologyι (p, 0) ((p, 0) + (r, 1 - r))
      ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next_eq' rfl)
      (E.page_d_from_base_eq_zero hFQ p r hr _)).inv ≫ (E.iso r (r + 1) (p, 0) rfl hr).hom

/-- Every horizontal edge step `E_r^{p, 0} ⟶ E_{r + 1}^{p, 0}` is an epimorphism. -/
theorem epi_edgeBaseStep (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    (p r : ℤ) (hr : 2 ≤ r) : Epi (E.edgeBaseStep hFQ p r hr) := by
  dsimp [edgeBaseStep]; infer_instance

/-- **Vertical edge subobject step** `E_{r + 1}^{0, q} ⟶ E_r^{0, q}` (`r ≥ 2`). -/
noncomputable def edgeFiberStep (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    (q r : ℤ) (hr : 2 ≤ r := by lia) :
    (E.page (r + 1) (by lia)).X (0, q) ⟶ (E.page r hr).X (0, q) :=
  (E.iso r (r + 1) (0, q) rfl hr).inv ≫
    ((E.page r hr).isoHomologyπ (0 - r, q - (1 - r)) (0, q)
      ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev_eq'
        (_root_.Prod.ext (by dsimp; lia) (by dsimp; lia)))
      (E.page_d_to_fiber_eq_zero hFQ q r hr _)).inv ≫ (E.page r hr).iCycles (0, q)

/-- Every vertical edge step `E_{r + 1}^{0, q} ⟶ E_r^{0, q}` is a monomorphism. -/
theorem mono_edgeFiberStep (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    (q r : ℤ) (hr : 2 ≤ r) : Mono (E.edgeFiberStep hFQ q r hr) := by
  dsimp [edgeFiberStep]; infer_instance

/-- **Horizontal edge stabilization**: `E_r^{p, 0} ≅ E_{p + 2}^{p, 0}` for `p ≥ 0`, `r ≥ p + 2`. -/
noncomputable def edgeBaseStabilizationIso
    (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q))) {p r : ℤ} (hp : 0 ≤ p)
    (hr : p + 2 ≤ r) : (E.page r (by lia)).X (p, 0) ≅ (E.page (p + 2) (by lia)).X (p, 0) :=
  E.pageXIsoOfLEOfIsZero (r := p + 2) (by lia) (pq := (p, 0))
    (E.isZero_neighbour_of_firstQuadrant hFQ (by lia) (by omega) (by omega)) r hr

/-- Low-degree horizontal stabilization at `(1, 0)`: `E_r^{1, 0} ≅ E_2^{1, 0}` for `r ≥ 2`. -/
noncomputable def edgeBaseOneIso (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    {r : ℤ} (hr : 2 ≤ r) : (E.page r hr).X (1, 0) ≅ (E.page 2).X (1, 0) :=
  E.pageXIsoOfLEOfIsZero (r := 2) le_rfl (pq := (1, 0))
    (E.isZero_neighbour_of_firstQuadrant hFQ le_rfl (by omega) (by omega)) r hr

/-- Low-degree horizontal stabilization at `(2, 0)`: `E_r^{2, 0} ≅ E_3^{2, 0}` for `r ≥ 3`. -/
noncomputable def edgeBaseTwoIso (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    {r : ℤ} (hr : 3 ≤ r) : (E.page r (by lia)).X (2, 0) ≅ (E.page 3).X (2, 0) :=
  E.pageXIsoOfLEOfIsZero (r := 3) (by lia) (pq := (2, 0))
    (E.isZero_neighbour_of_firstQuadrant hFQ (by lia) (by omega) (by omega)) r hr

/-- **Vertical edge stabilization**: `E_r^{0, q} ≅ E_{q + 2}^{0, q}` for `q ≥ 0`, `r ≥ q + 2`. -/
noncomputable def edgeFiberStabilizationIso
    (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q))) {q r : ℤ} (hq : 0 ≤ q)
    (hr : q + 2 ≤ r) : (E.page r (by lia)).X (0, q) ≅ (E.page (q + 2) (by lia)).X (0, q) :=
  E.pageXIsoOfLEOfIsZero (r := q + 2) (by lia) (pq := (0, q))
    (E.isZero_neighbour_of_firstQuadrant hFQ (by lia) (by omega) le_rfl) r hr

/-- The composite of the vertical edge step `edgeFiberStep` with `d_2` vanishes. -/
@[reassoc (attr := simp)] theorem edgeFiberStep_comp_d
    (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q))) (q : ℤ) :
    E.edgeFiberStep hFQ q 2 le_rfl ≫ (E.page 2).d (0, q) (2, q - 1) = 0 := by
  dsimp [edgeFiberStep]; rw [assoc, assoc, (E.page 2).iCycles_d, comp_zero, comp_zero]

/-- The composite of `d_2` with the horizontal edge step `edgeBaseStep` vanishes. -/
@[reassoc (attr := simp)] theorem d_comp_edgeBaseStep
    (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q))) (p : ℤ) :
    (E.page 2).d (p - 2, 1) (p, 0) ≫ E.edgeBaseStep hFQ p 2 le_rfl = 0 := by
  dsimp [edgeBaseStep]; rw [(E.page 2).d_pOpcycles_assoc, zero_comp]

/-- Exactness of `0 ⟶ E_3^{0, q} ⟶ E_2^{0, q} xrightarrow{d_2} E_2^{2, q - 1}` at `E_2^{0, q}`. -/
theorem exact_edgeFiberStep_d (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    (q : ℤ) : (ShortComplex.mk (E.edgeFiberStep hFQ q 2 le_rfl) ((E.page 2).d (0, q) (2, q - 1))
      (E.edgeFiberStep_comp_d hFQ q)).Exact := by
  have hnext : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next (0, q) = (2, q - 1) :=
    (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq' (_root_.Prod.ext rfl (by dsimp; lia))
  let e : (E.page 3).X (0, q) ≅ (E.page 2).cycles (0, q) := (E.iso 2 3 (0, q) rfl le_rfl).symm ≪≫
      ((E.page 2).isoHomologyπ (0 - 2, q - (1 - 2)) (0, q)
        ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq' (_root_.Prod.ext rfl (by dsimp; lia)))
        (E.page_d_to_fiber_eq_zero hFQ q 2 le_rfl _)).symm
  refine ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit
    ((E.page 2).cyclesIsKernel (0, q) (2, q - 1) hnext) ?_)
  exact Fork.ext e.symm (by simp [e, edgeFiberStep])

/-- Exactness of `E_2^{p - 2, 1} xrightarrow{d_2} E_2^{p, 0} ⟶ E_3^{p, 0} ⟶ 0` at `E_2^{p, 0}`. -/
theorem exact_d_edgeBaseStep (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    (p : ℤ) : (ShortComplex.mk ((E.page 2).d (p - 2, 1) (p, 0)) (E.edgeBaseStep hFQ p 2 le_rfl)
      (E.d_comp_edgeBaseStep hFQ p)).Exact := by
  have hprev : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev (p, 0) = (p - 2, 1) :=
    (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq' (_root_.Prod.ext (by dsimp; lia) rfl)
  let e : (E.page 2).opcycles (p, 0) ≅ (E.page 3).X (p, 0) :=
    ((E.page 2).isoHomologyι (p, 0) ((p, 0) + (2, 1 - 2))
      ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq' rfl)
      (E.page_d_from_base_eq_zero hFQ p 2 le_rfl _)).symm ≪≫ E.iso 2 3 (p, 0) rfl le_rfl
  refine ShortComplex.exact_of_g_is_cokernel _ (IsColimit.ofIsoColimit
    ((E.page 2).opcyclesIsCokernel (p - 2, 1) (p, 0) hprev) ?_)
  exact Cofork.ext e (by simp [e, edgeBaseStep])

/-- **Five-term exact sequence** of a first-quadrant `E₂` spectral sequence: splicing short-exact
`(α, β)` with `[Mono γ]` gives exactness at `H¹`, `E_2^{0, 1}`, and `E_2^{2, 0}`. -/
theorem fiveTerm_exact (hFQ : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2).X (p, q)))
    {H₁ H₂ : C} {α : (E.page 2).X (1, 0) ⟶ H₁} {β : H₁ ⟶ (E.page 3).X (0, 1)}
    (hαβ : α ≫ β = 0) (hSES : (ShortComplex.mk α β hαβ).ShortExact)
    (γ : (E.page 3).X (2, 0) ⟶ H₂) [Mono γ] :
    Mono α ∧
      (ShortComplex.mk α (β ≫ E.edgeFiberStep hFQ 1 2 le_rfl)
        (by rw [reassoc_of% hαβ, zero_comp])).Exact ∧
      (ShortComplex.mk (β ≫ E.edgeFiberStep hFQ 1 2 le_rfl) ((E.page 2).d (0, 1) (2, 0))
        (by rw [assoc, show E.edgeFiberStep hFQ 1 2 le_rfl ≫ (E.page 2).d (0, 1) (2, 0) = 0
          from E.edgeFiberStep_comp_d hFQ 1, comp_zero])).Exact ∧
      (ShortComplex.mk ((E.page 2).d (0, 1) (2, 0)) (E.edgeBaseStep hFQ 2 2 le_rfl ≫ γ)
        (by rw [← assoc, show (E.page 2).d (0, 1) (2, 0) ≫ E.edgeBaseStep hFQ 2 2 le_rfl = 0
          from E.d_comp_edgeBaseStep hFQ 2, zero_comp])).Exact := by
  have := E.mono_edgeFiberStep hFQ 1 2 le_rfl
  have : Epi β := hSES.epi_g
  exact ⟨hSES.mono_f, exact_comp_mono_right hSES.exact _,
    exact_epi_comp_left (E.exact_edgeFiberStep_d hFQ 1) β,
    exact_comp_mono_right (E.exact_d_edgeBaseStep hFQ 2) γ⟩
end FirstQuadrantEdge
end SpectralSequence

/-! ### 6. Exact-couple collapse criterion and `[Nontrivial]` witnesses over `ℤ` -/
namespace ExactCouple
section CollapseAndWitnesses
variable {R : Type u} [Ring R] {κ : Type w} [AddCommGroup κ] {degI degJ degK : κ}
/-- If `C.k` vanishes degreewise, then the derived connecting map `C.derivedK` also vanishes. -/
theorem derivedK_eq_zero_of_k_eq_zero {C : ExactCouple.{v} R κ degI degJ degK}
    (hk : ∀ p, C.k p = 0) (p : κ) : C.derivedK p = 0 := by
  rw [← cancel_epi (C.page.homologyπ p), ← cancel_mono (C.rangeIncl (p + (degK - degI))),
    assoc, homologyπ_comp_derivedK_assoc, cyclesToDerivedA_comp_rangeIncl, hk p]; simp

/-- Vanishing of `(C.iteratedDerived n₀).k` propagates and forces collapse from `(n₀ : ℤ) + 1`. -/
theorem isCollapsedFrom_of_iteratedDerived_k_eq_zero {C : ExactCouple.{v} R κ degI degJ degK}
    (n₀ : ℕ) (hk : ∀ p, (C.iteratedDerived n₀).k p = 0) :
    C.toSpectralSequence.IsCollapsedFrom ((n₀ : ℤ) + 1) (by lia) := by
  have hk_le : ∀ n, n₀ ≤ n → ∀ p, (C.iteratedDerived n).k p = 0 :=
    Nat.le_induction hk fun n _ ih p ↦ by
      dsimp [iteratedDerived, castDegK, derived]; rw [derivedK_eq_zero_of_k_eq_zero ih p, zero_comp]
  intro r hr p q
  by_cases hrel : (ComplexShape.up' (degK - (r - 1) • degI + degJ)).Rel p q
  · dsimp [ComplexShape.up'] at hrel; subst hrel
    change (C.pageCouple r (by lia)).page.d p _ = 0; rw [page_d_self, d]
    have hk0 : (C.pageCouple r (by lia)).k p = 0 := by
      dsimp [pageCouple, castDegK]; rw [hk_le (r - 1).toNat (by lia) p, zero_comp]
    rw [hk0, zero_comp]
  · exact (C.toSpectralSequence.page r (by lia)).shape p q hrel

/-- Even-integer submodule `2ℤ ≤ ℤ` for the `2`-primary Bockstein exact couple over `ℤ`. -/
abbrev evenSub : Submodule ℤ ℤ := LinearMap.range ((2 : ℕ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)

/-- Positive `[Nontrivial]` witness: `2`-Bockstein exact couple collapsing from page `1`. -/
def bocksteinCoupleInt : ExactCouple.{0} ℤ ℤ 0 0 0 where
  A _ := ModuleCat.of ℤ ℤ; E _ := ModuleCat.of ℤ (ℤ ⧸ evenSub)
  i _ := ModuleCat.ofHom ((2 : ℕ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  j _ := ModuleCat.ofHom evenSub.mkQ; k _ := 0
  exact_ij _ := LinearMap.exact_iff.mpr evenSub.ker_mkQ
  exact_jk _ := fun q ↦ ⟨fun _ ↦ Submodule.mkQ_surjective evenSub q, fun _ ↦ rfl⟩
  exact_ki _ := fun (a : ℤ) ↦ ⟨fun ha ↦ ⟨0, by
    have ha' : (2 : ℕ) • a = 0 := ha; rw [two_nsmul] at ha'; exact (by omega : a = 0).symm⟩,
    fun ⟨_, h⟩ ↦ by subst h; rfl⟩

/-- `bocksteinCoupleInt` has nontrivial `E_1`-modules (`ℤ ⧸ 2ℤ`) and collapses from page `1`. -/
theorem bocksteinCoupleInt_nontrivial_and_collapsed_one :
    Nontrivial ((bocksteinCoupleInt.toSpectralSequence.page 1 le_rfl).X 0) ∧
      bocksteinCoupleInt.toSpectralSequence.IsCollapsedFrom 1 le_rfl := by
  refine ⟨⟨(0 : ℤ ⧸ evenSub), Submodule.Quotient.mk (1 : ℤ), fun h ↦ ?_⟩,
    isCollapsedFrom_of_iteratedDerived_k_eq_zero 0 fun p ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero evenSub).mp h.symm
    have hm' : (2 : ℕ) • m = 1 := hm; rw [two_nsmul] at hm'; omega
  · dsimp [iteratedDerived, castDegK, bocksteinCoupleInt]; exact zero_comp

/-- Active `[Nontrivial]` `ℤ`-couple witness: `¬ IsCollapsedFrom 1` and `IsCollapsedFrom 2`. -/
def mulTwoSplitCoupleInt : ExactCouple.{0} ℤ ℤ 1 0 (-1) where
  A _ := ModuleCat.of ℤ (ℤ × ℤ); E _ := ModuleCat.of ℤ ((ℤ ⧸ evenSub) × (ℤ × ℤ))
  i _ := ModuleCat.ofHom (((2 : ℕ) • LinearMap.id).prodMap (0 : ℤ →ₗ[ℤ] ℤ))
  j _ := ModuleCat.ofHom (evenSub.mkQ.prodMap (LinearMap.inl ℤ ℤ ℤ))
  k _ := ModuleCat.ofHom ((LinearMap.inr ℤ ℤ ℤ).comp
    ((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ (ℤ ⧸ evenSub) (ℤ × ℤ))))
  exact_ij _ := by
    rintro ⟨a, b⟩; refine ⟨fun h ↦ ?_, fun ⟨⟨m, _⟩, hm⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := (LinearMap.exact_iff.mpr evenSub.ker_mkQ a).mp (congrArg (·.1) h)
      exact ⟨(m, 0), _root_.Prod.ext hm (congrArg (·.2.1) h).symm⟩
    · have hm1 : (2 : ℕ) • m = a := congrArg (·.1) hm
      have hm2 : (0 : ℤ) = b := congrArg (·.2) hm
      subst hm1 hm2
      exact _root_.Prod.ext ((Submodule.Quotient.mk_eq_zero evenSub).mpr ⟨m, rfl⟩) rfl
  exact_jk _ := by
    rintro ⟨q, x, y⟩; refine ⟨fun h ↦ ?_, fun ⟨⟨a, b⟩, hab⟩ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective evenSub q
      exact ⟨(a, x), _root_.Prod.ext rfl (_root_.Prod.ext rfl (congrArg (·.2) h).symm)⟩
    · have hy : (0 : ℤ) = y := congrArg (·.2.2) hab; subst hy; rfl
  exact_ki _ := by
    rintro ⟨a, b⟩; refine ⟨fun h ↦ ?_, fun ⟨⟨_, _, y⟩, hy⟩ ↦ ?_⟩
    · have ha0 : (2 : ℕ) • a = 0 := congrArg (·.1) h; rw [two_nsmul] at ha0
      exact ⟨(0, (0, b)), _root_.Prod.ext (by omega : (0 : ℤ) = a) rfl⟩
    · have ha : (0 : ℤ) = a := congrArg (·.1) hy; subst ha; rfl

/-- `mulTwoSplitCoupleInt.toSpectralSequence` fails `IsCollapsedFrom 1` and collapses at `2`. -/
theorem mulTwoSplitCoupleInt_collapse_witness :
    Nontrivial ((mulTwoSplitCoupleInt.toSpectralSequence.page 1 le_rfl).X 0) ∧
      ¬ mulTwoSplitCoupleInt.toSpectralSequence.IsCollapsedFrom 1 le_rfl ∧
      mulTwoSplitCoupleInt.toSpectralSequence.IsCollapsedFrom 2 (by lia) := by
  let x₁ : (mulTwoSplitCoupleInt.toSpectralSequence.page 1 le_rfl).X 0 :=
    ((0 : ℤ ⧸ evenSub), ((0 : ℤ), (1 : ℤ)))
  refine ⟨⟨(0 : (ℤ ⧸ evenSub) × (ℤ × ℤ)), x₁, fun h ↦ zero_ne_one (congrArg (·.2.2) h)⟩,
    fun hcol ↦ ?_, isCollapsedFrom_of_iteratedDerived_k_eq_zero 1 fun p ↦ ?_⟩
  · have happ := congr($(hcol 1 le_rfl 0 (-1)) x₁)
    have hval : ((mulTwoSplitCoupleInt.toSpectralSequence.page 1 le_rfl).d 0 (-1)) x₁ =
        ((0 : ℤ ⧸ evenSub), ((1 : ℤ), (0 : ℤ))) := by
      dsimp [toSpectralSequence, pageCouple, iteratedDerived]
      rw [page_d_eq_of_add_eq _ (by norm_num)]; rfl
    rw [hval] at happ; exact one_ne_zero (congrArg (·.2.1) happ)
  · change (mulTwoSplitCoupleInt.iteratedDerived 0).derivedK p ≫ _ = 0
    suffices hdk : (mulTwoSplitCoupleInt.iteratedDerived 0).derivedK p = 0 by rw [hdk, zero_comp]
    rw [← cancel_epi ((mulTwoSplitCoupleInt.iteratedDerived 0).page.homologyπ p),
      ← cancel_mono ((mulTwoSplitCoupleInt.iteratedDerived 0).rangeIncl _),
      assoc, homologyπ_comp_derivedK_assoc, cyclesToDerivedA_comp_rangeIncl, comp_zero, zero_comp]
    ext z
    have hdz : ((mulTwoSplitCoupleInt.iteratedDerived 0).page.d p (p + (-1 + 0)))
        (((mulTwoSplitCoupleInt.iteratedDerived 0).page.iCycles p) z) = 0 :=
      congr($((mulTwoSplitCoupleInt.iteratedDerived 0).page.iCycles_d p (p + (-1 + 0))) z)
    rw [page_d_eq_of_add_eq _ (by lia)] at hdz
    exact _root_.Prod.ext rfl (congrArg (·.2.1) hdz)
end CollapseAndWitnesses
end ExactCouple
end CategoryTheory
