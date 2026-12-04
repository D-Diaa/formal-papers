module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PaperLib.Order.Filter.RudinKeisler
public import TauCeti.Order.Filter.Germ
public import TauCeti.Order.Filter.Germ.RingHom

/-!
# Filter Germ Homomorphisms, Idempotent Annihilators, and Maximal Ideal Correspondence

This module develops the algebraic and ideal-theoretic bridge between `Filter.Germ` homomorphisms
(`TauCeti.Order.Filter.Germ`, `TauCeti.Order.Filter.Germ.RingHom`), commutative ideal theory,
and ultrafilter extensions / Rudin–Keisler equivalences (`PaperLib.Order.Filter.RudinKeisler`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Order.Filter.compTendstoAlgHom`,
  `PaperLib.Order.Filter.mapGermAlgHomOfAlgHom`: pullback and pushforward $A$-algebra
  homomorphisms on `Filter.Germ`.
- `PaperLib.Order.Filter.germIndicator`: characteristic idempotent germ taking value `1` on a set
  and `0` on its complement.
- `PaperLib.Order.Filter.ultrafilterGermField`: explicit `Field` structure on
  `Filter.Germ (U : Filter α) K` for an ultrafilter `U` and a field `K`.
- `PaperLib.Order.Filter.germIdealOfUltrafilter`,
  `PaperLib.Order.Filter.ultrafilterOfPrimeIdeal`,
  `PaperLib.Order.Filter.quotientGermIdealEquiv`,
  `PaperLib.Order.Filter.quotientGermIdealAlgEquiv`,
  `PaperLib.Order.Filter.primeIdealEquivUltrafilterExtension`,
  `PaperLib.Order.Filter.maximalIdealEquivUltrafilterExtension`: maps and equivalences relating
  prime/maximal ideals of `Filter.Germ l K` to ultrafilters extending `l`.
- `PaperLib.Order.Filter.compTendstoRingEquivOfMapEqOfIsInjMod`,
  `PaperLib.Order.Filter.compTendstoAlgEquivOfMapEqOfIsInjMod`,
  `PaperLib.Order.Filter.rudinKeislerCompTendstoRingIso`,
  `PaperLib.Order.Filter.rudinKeislerCompTendstoAlgIso`: ring and $A$-algebra isomorphisms
  induced by Rudin–Keisler maps.

## Main results

- **Bifunctoriality and naturality**: functoriality of `Filter.Germ.compTendstoRingHom`,
  `RingHom.mapGerm`, `PaperLib.Order.Filter.compTendstoAlgHom`, and
  `PaperLib.Order.Filter.mapGermAlgHomOfAlgHom`, together with
  `PaperLib.Order.Filter.mapGerm_comp_compTendstoRingHom` and
  `PaperLib.Order.Filter.mapGermAlgHom_comp_compTendsto_comm`.
- **Zero-divisors and annihilators**:
  `PaperLib.Order.Filter.coe_mem_nonZeroDivisors_iff`,
  `PaperLib.Order.Filter.annihilator_span_coe_eq_span_germIndicator`, and
  `PaperLib.Order.Filter.germZeroDivisor_annihilator_filterSet`.
- **Ultrafilter germ fields and ideal correspondence**:
  `PaperLib.Order.Filter.ultrafilterGerm_field_of_fieldValues`,
  `PaperLib.Order.Filter.isField_germ_iff_isUltrafilter`,
  `PaperLib.Order.Filter.isDomain_germ_iff_isField`,
  `PaperLib.Order.Filter.germIdealOfUltrafilter_isMaximal`,
  `PaperLib.Order.Filter.isPrime_iff_isMaximal_germ`, and
  `PaperLib.Order.Filter.primeIdeal_eq_span_idempotents_germ`.
- **Rudin–Keisler invariance and witnesses**:
  `PaperLib.Order.Filter.rudinKeisler_compTendstoRingHom_iso`,
  `PaperLib.Order.Filter.rudinKeislerEquiv_nonempty_ringEquiv`,
  `PaperLib.Order.Filter.rudinKeislerEquiv_nonempty_algEquiv`,
  `PaperLib.Order.Filter.rudinKeislerLe_exists_injective_algHom`, and separating witnesses over
  `ℚ`.

## References

- Leonard Gillman and Meyer Jerison, *Rings of Continuous Functions*, Springer, 1960,
  `doi:10.1007/978-1-4615-7819-2`.
- M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Addison-Wesley, 1969,
  MR0242802.
- Melvin Hochster, *Prime ideal structure in commutative rings*, Transactions of the American
  Mathematical Society, 1969, `doi:10.1090/s0002-9947-1969-0251026-x`.
- Andreas Blass, *The Rudin-Keisler ordering of P-points*, Transactions of the American
  Mathematical Society, 179 (1973), 145–166, `doi:10.1090/s0002-9947-1973-0354350-6`.
- Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN 0-521-58713-1.
-/

public section

namespace PaperLib.Order.Filter

/-! ### Section 1: Bifunctoriality and Naturality of Germ Homomorphisms -/

section Bifunctoriality

variable {α β γ R S T A : Type*}

/-- Identity law for `Filter.Germ.compTendstoRingHom`. -/
theorem compTendstoRingHom_id (l : Filter α) (R : Type*) [Semiring R] :
    Filter.Germ.compTendstoRingHom (R := R) (id : α → α) Filter.tendsto_id =
      RingHom.id (Filter.Germ l R) := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u => simp

/-- Contravariant functoriality for `Filter.Germ.compTendstoRingHom`. -/
theorem compTendstoRingHom_comp [Semiring R] {l₁ : Filter α} {l₂ : Filter β} {l₃ : Filter γ}
    {f : α → β} (hf : Filter.Tendsto f l₁ l₂) {g : β → γ} (hg : Filter.Tendsto g l₂ l₃) :
    (Filter.Germ.compTendstoRingHom (R := R) f hf).comp
        (Filter.Germ.compTendstoRingHom (R := R) g hg) =
      Filter.Germ.compTendstoRingHom (R := R) (g ∘ f) (hg.comp hf) := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    simp only [RingHom.coe_comp, Function.comp_apply, Filter.Germ.compTendstoRingHom_apply,
      Filter.Germ.coe_compTendsto]
    rfl

/-- Compatibility of `Filter.Germ.compTendstoRingHom` with `Filter.Germ.coeRingHom`. -/
theorem compTendstoRingHom_coeRingHom_apply [Semiring R] {l : Filter α} {l' : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l l') (u : β → R) :
    Filter.Germ.compTendstoRingHom (R := R) f hf (Filter.Germ.coeRingHom l' u) =
      Filter.Germ.coeRingHom l (u ∘ f) := by
  simp only [Filter.Germ.compTendstoRingHom_apply, Filter.Germ.coe_coeRingHom,
    Filter.Germ.coe_compTendsto]

/-- If `Filter.map f l = l'`, then `Filter.Germ.compTendstoRingHom f hf` is injective. -/
theorem compTendstoRingHom_injective_of_map_eq [Semiring R] {l : Filter α} {l' : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l l') (hmap : Filter.map f l = l') :
    Function.Injective (Filter.Germ.compTendstoRingHom (R := R) f hf) := by
  intro s₁ s₂ hEq
  induction s₁, s₂ using Filter.Germ.inductionOn₂ with
  | h u₁ u₂ =>
    rw [Filter.Germ.compTendstoRingHom_apply, Filter.Germ.compTendstoRingHom_apply,
      Filter.Germ.coe_compTendsto, Filter.Germ.coe_compTendsto, Filter.Germ.coe_eq] at hEq
    rw [Filter.Germ.coe_eq, ← hmap]
    exact hEq

/-- If `f` is injective modulo `l` (`l.IsInjMod f`), then `Filter.Germ.compTendstoRingHom f hf`
is surjective. -/
theorem compTendstoRingHom_surjective_of_isInjMod [Semiring R] {l : Filter α} {l' : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l l') (hinj : l.IsInjMod f) :
    Function.Surjective (Filter.Germ.compTendstoRingHom (R := R) f hf) := by
  classical
  obtain ⟨X, hXl, hfinj⟩ := Filter.isInjMod_iff.mp hinj
  intro s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    let v : β → R := fun y ↦ if hy : ∃ x ∈ X, f x = y then u (Classical.choose hy) else 0
    refine ⟨(v : Filter.Germ l' R), ?_⟩
    rw [Filter.Germ.compTendstoRingHom_apply, Filter.Germ.coe_compTendsto, Filter.Germ.coe_eq]
    filter_upwards [hXl] with x hx
    have hex : ∃ x' ∈ X, f x' = f x := ⟨x, hx, rfl⟩
    have hch_mem : Classical.choose hex ∈ X := (Classical.choose_spec hex).1
    have hch_eq : f (Classical.choose hex) = f x := (Classical.choose_spec hex).2
    have hx_eq : Classical.choose hex = x := hfinj hch_mem hx hch_eq
    change v (f x) = u x
    rw [show v (f x) = u (Classical.choose hex) from dite_eq_left hex, hx_eq]

/-- If `Filter.map f l = l'` and `l.IsInjMod f`, then `Filter.Germ.compTendstoRingHom f hf` is
bijective. -/
theorem compTendstoRingHom_bijective_of_map_eq_of_isInjMod [Semiring R] {l : Filter α}
    {l' : Filter β} (f : α → β) (hf : Filter.Tendsto f l l') (hmap : Filter.map f l = l')
    (hinj : l.IsInjMod f) :
    Function.Bijective (Filter.Germ.compTendstoRingHom (R := R) f hf) :=
  ⟨compTendstoRingHom_injective_of_map_eq f hf hmap,
    compTendstoRingHom_surjective_of_isInjMod f hf hinj⟩

/-- Identity law for `RingHom.mapGerm`. -/
theorem mapGerm_id (l : Filter α) (R : Type*) [Semiring R] :
    (RingHom.id R).mapGerm l = RingHom.id (Filter.Germ l R) := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u => simp

/-- Covariant functoriality for `RingHom.mapGerm`. -/
theorem mapGerm_comp [Semiring R] [Semiring S] [Semiring T] (ψ : S →+* T) (φ : R →+* S)
    (l : Filter α) :
    (ψ.comp φ).mapGerm l = (ψ.mapGerm l).comp (φ.mapGerm l) := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    simp only [RingHom.mapGerm_coe, RingHom.coe_comp, Function.comp_apply]
    rfl

/-- Compatibility of `RingHom.mapGerm` with `Filter.Germ.coeRingHom`. -/
theorem mapGerm_coeRingHom_apply [Semiring R] [Semiring S] (φ : R →+* S) (l : Filter α)
    (u : α → R) :
    φ.mapGerm l (Filter.Germ.coeRingHom l u) = Filter.Germ.coeRingHom l (φ ∘ u) := by
  simp only [Filter.Germ.coe_coeRingHom, RingHom.mapGerm_coe]

/-- A surjective ring homomorphism induces a surjective homomorphism on germs. -/
theorem mapGerm_surjective [Semiring R] [Semiring S] (φ : R →+* S) (l : Filter α)
    (hφ : Function.Surjective φ) : Function.Surjective (φ.mapGerm l) := by
  classical
  intro s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    choose g hg using fun y : S ↦ hφ y
    refine ⟨((fun x ↦ g (u x)) : Filter.Germ l R), ?_⟩
    rw [RingHom.mapGerm_coe, Filter.Germ.coe_eq]
    exact Filter.Eventually.of_forall fun x ↦ hg (u x)

/-- A bijective ring homomorphism induces a bijective homomorphism on germs. -/
theorem mapGerm_bijective [Semiring R] [Semiring S] (φ : R →+* S) (l : Filter α)
    (hφ : Function.Bijective φ) : Function.Bijective (φ.mapGerm l) :=
  ⟨φ.mapGerm_injective l hφ.1, mapGerm_surjective φ l hφ.2⟩

/-- Pullback of algebra-valued germs along a map `f : α → β` with `Filter.Tendsto f l l'`, as
an `A`-algebra homomorphism. -/
def compTendstoAlgHom (A : Type*) {R : Type*} [CommSemiring A] [Semiring R] [Algebra A R]
    {l : Filter α} {l' : Filter β} (f : α → β) (hf : Filter.Tendsto f l l') :
    Filter.Germ l' R →ₐ[A] Filter.Germ l R :=
  Filter.Germ.compTendsto'AlgHom (R := A) (f : Filter.Germ l β) hf.germ_tendsto

/-- Definitional unfolding of `compTendstoAlgHom`. -/
theorem compTendstoAlgHom_def (A : Type*) {R : Type*} [CommSemiring A] [Semiring R] [Algebra A R]
    {l : Filter α} {l' : Filter β} (f : α → β) (hf : Filter.Tendsto f l l') :
    compTendstoAlgHom A (R := R) f hf =
      Filter.Germ.compTendsto'AlgHom (R := A) (f : Filter.Germ l β) hf.germ_tendsto := by
  rfl

/-- Application formula for `compTendstoAlgHom`. -/
@[simp]
theorem compTendstoAlgHom_apply (A : Type*) {R : Type*} [CommSemiring A] [Semiring R] [Algebra A R]
    {l : Filter α} {l' : Filter β} (f : α → β) (hf : Filter.Tendsto f l l')
    (s : Filter.Germ l' R) :
    compTendstoAlgHom A (R := R) f hf s = s.compTendsto f hf := by
  rw [compTendstoAlgHom_def, Filter.Germ.compTendsto'AlgHom_apply, Filter.Germ.compTendsto'_coe]

/-- Underlying ring homomorphism of `compTendstoAlgHom` equals `Filter.Germ.compTendstoRingHom`. -/
theorem compTendstoAlgHom_toRingHom (A : Type*) {R : Type*} [CommSemiring A] [Semiring R]
    [Algebra A R] {l : Filter α} {l' : Filter β} (f : α → β) (hf : Filter.Tendsto f l l') :
    (compTendstoAlgHom A (R := R) f hf).toRingHom =
      Filter.Germ.compTendstoRingHom (R := R) f hf := by
  ext s
  simp

/-- Surjectivity of `compTendstoAlgHom` when `f` is injective modulo `l`. -/
theorem compTendstoAlgHom_surjective_of_isInjMod (A : Type*) {R : Type*} [CommSemiring A]
    [Semiring R] [Algebra A R] {l : Filter α} {l' : Filter β} (f : α → β)
    (hf : Filter.Tendsto f l l') (hinj : l.IsInjMod f) :
    Function.Surjective (compTendstoAlgHom A (R := R) f hf) := by
  intro s
  obtain ⟨t, ht⟩ := compTendstoRingHom_surjective_of_isInjMod (R := R) f hf hinj s
  refine ⟨t, ?_⟩
  simpa using ht

/-- Bijectivity of `compTendstoAlgHom` when `Filter.map f l = l'` and `l.IsInjMod f`. -/
theorem compTendstoAlgHom_bijective_of_map_eq_of_isInjMod (A : Type*) {R : Type*} [CommSemiring A]
    [Semiring R] [Algebra A R] {l : Filter α} {l' : Filter β} (f : α → β)
    (hf : Filter.Tendsto f l l') (hmap : Filter.map f l = l') (hinj : l.IsInjMod f) :
    Function.Bijective (compTendstoAlgHom A (R := R) f hf) := by
  refine ⟨fun x y hxy ↦ ?_, compTendstoAlgHom_surjective_of_isInjMod A f hf hinj⟩
  apply compTendstoRingHom_injective_of_map_eq (R := R) f hf hmap
  simpa using hxy

/-- Identity law for `compTendstoAlgHom`. -/
@[simp]
theorem compTendstoAlgHom_id (A R : Type*) [CommSemiring A] [Semiring R] [Algebra A R]
    (l : Filter α) :
    compTendstoAlgHom A (R := R) (id : α → α) Filter.tendsto_id =
      AlgHom.id A (Filter.Germ l R) := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u => simp

/-- Contravariant functoriality for `compTendstoAlgHom`. -/
theorem compTendstoAlgHom_comp (A : Type*) {R : Type*} [CommSemiring A] [Semiring R] [Algebra A R]
    {l₁ : Filter α} {l₂ : Filter β} {l₃ : Filter γ} {f : α → β} (hf : Filter.Tendsto f l₁ l₂)
    {g : β → γ} (hg : Filter.Tendsto g l₂ l₃) :
    (compTendstoAlgHom A (R := R) f hf).comp (compTendstoAlgHom A (R := R) g hg) =
      compTendstoAlgHom A (R := R) (g ∘ f) (hg.comp hf) := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    simp only [AlgHom.coe_comp, Function.comp_apply, compTendstoAlgHom_apply,
      Filter.Germ.coe_compTendsto]
    rfl

/-- Compatibility of `compTendstoAlgHom` with `Filter.Germ.coeAlgHom`. -/
theorem compTendstoAlgHom_coeAlgHom_apply (A : Type*) {R : Type*} [CommSemiring A] [Semiring R]
    [Algebra A R] {l : Filter α} {l' : Filter β} (f : α → β) (hf : Filter.Tendsto f l l')
    (u : β → R) :
    compTendstoAlgHom A (R := R) f hf (Filter.Germ.coeAlgHom (R := A) l' u) =
      Filter.Germ.coeAlgHom (R := A) l (u ∘ f) := by
  simp only [compTendstoAlgHom_apply, Filter.Germ.coeAlgHom_apply, Filter.Germ.coe_compTendsto]

/-- Compatibility of `RingHom.mapGerm` with the pointwise `A`-algebra structure on germs when
applied to an `A`-algebra homomorphism. -/
theorem algHom_mapGerm_algebraMap {A R S : Type*} [CommSemiring A] [Semiring R] [Semiring S]
    [Algebra A R] [Algebra A S] (φ : R →ₐ[A] S) (l : Filter α) (a : A) :
    (φ : R →+* S).mapGerm l (algebraMap A (Filter.Germ l R) a) =
      algebraMap A (Filter.Germ l S) a := by
  rw [Filter.Germ.algebraMap_eq, Filter.Germ.algebraMap_eq, RingHom.mapGerm_coe]
  congr 1
  funext _
  exact φ.commutes a

/-- Lift an `A`-algebra homomorphism `φ : R →ₐ[A] S` to germs via `RingHom.mapGermAlgHom`. -/
def mapGermAlgHomOfAlgHom {A R S : Type*} [CommSemiring A] [Semiring R] [Semiring S]
    [Algebra A R] [Algebra A S] (φ : R →ₐ[A] S) (l : Filter α) :
    Filter.Germ l R →ₐ[A] Filter.Germ l S :=
  (φ : R →+* S).mapGermAlgHom l (algHom_mapGerm_algebraMap φ l)

/-- Function coercion of `mapGermAlgHomOfAlgHom`. -/
@[simp]
theorem coe_mapGermAlgHomOfAlgHom {A R S : Type*} [CommSemiring A] [Semiring R] [Semiring S]
    [Algebra A R] [Algebra A S] (φ : R →ₐ[A] S) (l : Filter α) :
    ⇑(mapGermAlgHomOfAlgHom φ l) = (φ : R →+* S).mapGerm l := by
  rw [mapGermAlgHomOfAlgHom, RingHom.coe_mapGermAlgHom]

/-- Application formula for `mapGermAlgHomOfAlgHom`. -/
theorem mapGermAlgHomOfAlgHom_apply {A R S : Type*} [CommSemiring A] [Semiring R] [Semiring S]
    [Algebra A R] [Algebra A S] (φ : R →ₐ[A] S) (l : Filter α) (s : Filter.Germ l R) :
    mapGermAlgHomOfAlgHom φ l s = (φ : R →+* S).mapGerm l s := by
  rw [coe_mapGermAlgHomOfAlgHom]

/-- Underlying ring homomorphism of `mapGermAlgHomOfAlgHom`. -/
theorem mapGermAlgHomOfAlgHom_toRingHom {A R S : Type*} [CommSemiring A] [Semiring R] [Semiring S]
    [Algebra A R] [Algebra A S] (φ : R →ₐ[A] S) (l : Filter α) :
    (mapGermAlgHomOfAlgHom φ l).toRingHom = (φ : R →+* S).mapGerm l := by
  ext s
  simp

/-- Compatibility of `mapGermAlgHomOfAlgHom` with `Filter.Germ.coeAlgHom`. -/
theorem mapGermAlgHomOfAlgHom_coeAlgHom_apply {A R S : Type*} [CommSemiring A] [Semiring R]
    [Semiring S] [Algebra A R] [Algebra A S] (φ : R →ₐ[A] S) (l : Filter α) (u : α → R) :
    mapGermAlgHomOfAlgHom φ l (Filter.Germ.coeAlgHom (R := A) l u) =
      Filter.Germ.coeAlgHom (R := A) l (φ ∘ u) := by
  simp only [coe_mapGermAlgHomOfAlgHom, Filter.Germ.coeAlgHom_apply, RingHom.mapGerm_coe]
  rfl

/-- Identity law for `mapGermAlgHomOfAlgHom`. -/
@[simp]
theorem mapGermAlgHomOfAlgHom_id (A R : Type*) [CommSemiring A] [Semiring R] [Algebra A R]
    (l : Filter α) :
    mapGermAlgHomOfAlgHom (AlgHom.id A R) l = AlgHom.id A (Filter.Germ l R) := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u => simp

/-- Covariant functoriality for `mapGermAlgHomOfAlgHom`. -/
theorem mapGermAlgHomOfAlgHom_comp {A R S T : Type*} [CommSemiring A] [Semiring R] [Semiring S]
    [Semiring T] [Algebra A R] [Algebra A S] [Algebra A T] (ψ : S →ₐ[A] T) (φ : R →ₐ[A] S)
    (l : Filter α) :
    mapGermAlgHomOfAlgHom (ψ.comp φ) l =
      (mapGermAlgHomOfAlgHom ψ l).comp (mapGermAlgHomOfAlgHom φ l) := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    simp only [coe_mapGermAlgHomOfAlgHom, AlgHom.coe_comp, Function.comp_apply,
      AlgHom.coe_toRingHom, RingHom.mapGerm_coe]
    rfl

/-- Bifunctorial naturality square for `RingHom.mapGerm` and `Filter.Germ.compTendstoRingHom`. -/
theorem mapGerm_comp_compTendstoRingHom [Semiring R] [Semiring S] (φ : R →+* S)
    {l : Filter α} {l' : Filter β} (f : α → β) (hf : Filter.Tendsto f l l') :
    (φ.mapGerm l).comp (Filter.Germ.compTendstoRingHom f hf) =
      (Filter.Germ.compTendstoRingHom f hf).comp (φ.mapGerm l') := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    simp only [RingHom.coe_comp, Function.comp_apply, Filter.Germ.compTendstoRingHom_apply,
      Filter.Germ.coe_compTendsto, RingHom.mapGerm_coe]
    rfl

/-- Bifunctorial naturality square for `RingHom.mapGermAlgHom` and `compTendstoAlgHom`. -/
theorem mapGermAlgHom_comp_compTendsto_comm {A R S : Type*} [CommSemiring A] [Semiring R]
    [Semiring S] [Algebra A R] [Algebra A S] (φ : R →+* S) {l : Filter α} {l' : Filter β}
    (hl : ∀ a : A, φ.mapGerm l (algebraMap A (Filter.Germ l R) a) =
      algebraMap A (Filter.Germ l S) a)
    (hl' : ∀ a : A, φ.mapGerm l' (algebraMap A (Filter.Germ l' R) a) =
      algebraMap A (Filter.Germ l' S) a)
    (f : α → β) (hf : Filter.Tendsto f l l') :
    (φ.mapGermAlgHom l hl).comp (compTendstoAlgHom A f hf) =
      (compTendstoAlgHom A f hf).comp (φ.mapGermAlgHom l' hl') := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    simp only [AlgHom.coe_comp, Function.comp_apply, RingHom.coe_mapGermAlgHom,
      compTendstoAlgHom_apply, Filter.Germ.coe_compTendsto, RingHom.mapGerm_coe]
    rfl

/-- Bifunctorial naturality square for `RingHom.mapGermAlgHom` and
`Filter.Germ.compTendsto'AlgHom` along a germ tending to `l'`. -/
theorem mapGermAlgHom_comp_compTendsto'_comm {A R S : Type*} [CommSemiring A] [Semiring R]
    [Semiring S] [Algebra A R] [Algebra A S] (φ : R →+* S) {l : Filter α} {l' : Filter β}
    (hl : ∀ a : A, φ.mapGerm l (algebraMap A (Filter.Germ l R) a) =
      algebraMap A (Filter.Germ l S) a)
    (hl' : ∀ a : A, φ.mapGerm l' (algebraMap A (Filter.Germ l' R) a) =
      algebraMap A (Filter.Germ l' S) a)
    (g : Filter.Germ l β) (hg : g.Tendsto l') :
    (φ.mapGermAlgHom l hl).comp (Filter.Germ.compTendsto'AlgHom (R := A) g hg) =
      (Filter.Germ.compTendsto'AlgHom (R := A) g hg).comp (φ.mapGermAlgHom l' hl') := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    revert hg
    induction g using Filter.Germ.inductionOn with
    | h g =>
      intro hg
      simp only [AlgHom.coe_comp, Function.comp_apply, RingHom.coe_mapGermAlgHom,
        Filter.Germ.compTendsto'AlgHom_apply, Filter.Germ.coe_compTendsto', Filter.Germ.map_coe,
        RingHom.mapGerm_coe]
      rfl

/-- Bifunctorial naturality square for `AlgHom` lifts `mapGermAlgHomOfAlgHom` and
`compTendstoAlgHom`. -/
theorem mapGermAlgHomOfAlgHom_comp_compTendsto_comm {A R S : Type*} [CommSemiring A] [Semiring R]
    [Semiring S] [Algebra A R] [Algebra A S] (φ : R →ₐ[A] S) {l : Filter α} {l' : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l l') :
    (mapGermAlgHomOfAlgHom φ l).comp (compTendstoAlgHom A f hf) =
      (compTendstoAlgHom A f hf).comp (mapGermAlgHomOfAlgHom φ l') :=
  mapGermAlgHom_comp_compTendsto_comm (φ : R →+* S)
    (algHom_mapGerm_algebraMap φ l) (algHom_mapGerm_algebraMap φ l') f hf

end Bifunctoriality

/-! ### Section 2: Characteristic Idempotent Germs, Zero-Divisors, and Annihilators -/

section IdempotentsAndAnnihilators

variable {α β R S : Type*}

/-- The characteristic indicator germ `germIndicator l R S` taking value `1` on `S` and `0` on
`Sᶜ`. -/
noncomputable def germIndicator (l : Filter α) (R : Type*) [Zero R] [One R] (S : Set α) :
    Filter.Germ l R :=
  ((fun x : α ↦ @ite R (x ∈ S) (Classical.propDecidable (x ∈ S)) (1 : R) 0 : α → R) :
    Filter.Germ l R)

/-- Definitional unfolding of `germIndicator`. -/
theorem germIndicator_def (l : Filter α) (R : Type*) [Zero R] [One R] (S : Set α) :
    germIndicator l R S =
      ((fun x : α ↦ @ite R (x ∈ S) (Classical.propDecidable (x ∈ S)) (1 : R) 0 : α → R) :
        Filter.Germ l R) := by
  rfl

/-- `germIndicator` of `Set.univ` equals `1`. -/
@[simp]
theorem germIndicator_univ (l : Filter α) (R : Type*) [Zero R] [One R] :
    germIndicator l R Set.univ = 1 := by
  rw [germIndicator_def, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
  exact Filter.Eventually.of_forall fun x ↦ by simp

/-- `germIndicator` of `∅` equals `0`. -/
@[simp]
theorem germIndicator_empty (l : Filter α) (R : Type*) [Zero R] [One R] :
    germIndicator l R ∅ = 0 := by
  rw [germIndicator_def, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  exact Filter.Eventually.of_forall fun x ↦ by simp

/-- `germIndicator l R S = 1` iff `S ∈ l` (for nontrivial `R`). -/
@[simp]
theorem germIndicator_eq_one_iff [Zero R] [One R] [NeZero (1 : R)] (l : Filter α) (S : Set α) :
    germIndicator l R S = 1 ↔ S ∈ l := by
  rw [germIndicator_def, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
  refine ⟨fun h ↦ Filter.mem_of_superset h fun x hx ↦ ?_, fun h ↦ ?_⟩
  · by_contra hxS
    have hx' : @ite R (x ∈ S) (Classical.propDecidable (x ∈ S)) 1 0 = 1 := hx
    simp [hxS] at hx'
  · filter_upwards [h] with x hx
    simp [hx]

/-- `germIndicator l R S = 0` iff `Sᶜ ∈ l` (for nontrivial `R`). -/
@[simp]
theorem germIndicator_eq_zero_iff [Zero R] [One R] [NeZero (1 : R)] (l : Filter α) (S : Set α) :
    germIndicator l R S = 0 ↔ Sᶜ ∈ l := by
  rw [germIndicator_def, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  refine ⟨fun h ↦ Filter.mem_of_superset h fun x hx ↦ ?_, fun h ↦ ?_⟩
  · intro hxS
    have hx' : @ite R (x ∈ S) (Classical.propDecidable (x ∈ S)) 1 0 = 0 := hx
    simp [hxS] at hx'
  · filter_upwards [h] with x hx
    have hx' : x ∉ S := hx
    simp [hx']

/-- Sum identity `germIndicator l R S + germIndicator l R Sᶜ = 1`. -/
@[simp]
theorem germIndicator_add_compl [AddMonoidWithOne R] (l : Filter α) (S : Set α) :
    germIndicator l R S + germIndicator l R Sᶜ = 1 := by
  rw [germIndicator_def, germIndicator_def, ← Filter.Germ.coe_add, ← Filter.Germ.coe_one,
    Filter.Germ.coe_eq]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-- Complement formula `germIndicator l R Sᶜ = 1 - germIndicator l R S`. -/
theorem germIndicator_compl [Ring R] (l : Filter α) (S : Set α) :
    germIndicator l R Sᶜ = 1 - germIndicator l R S :=
  eq_sub_of_add_eq' (germIndicator_add_compl l S)

/-- Intersection multiplicativity for characteristic germs. -/
@[simp]
theorem germIndicator_inter [MulZeroOneClass R] (l : Filter α) (S T : Set α) :
    germIndicator l R (S ∩ T) = germIndicator l R S * germIndicator l R T := by
  rw [germIndicator_def, germIndicator_def, germIndicator_def, ← Filter.Germ.coe_mul,
    Filter.Germ.coe_eq]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]

/-- Orthogonality of complementary characteristic germs. -/
@[simp]
theorem germIndicator_mul_compl [MulZeroOneClass R] (l : Filter α) (S : Set α) :
    germIndicator l R S * germIndicator l R Sᶜ = 0 := by
  rw [← germIndicator_inter, Set.inter_compl_self, germIndicator_empty]

/-- Inclusion monotonicity on characteristic germs: `S ⊆ T` implies
`germIndicator l R S * germIndicator l R T = germIndicator l R S`. -/
theorem germIndicator_mul_of_subset [MulZeroOneClass R] (l : Filter α) {S T : Set α} (h : S ⊆ T) :
    germIndicator l R S * germIndicator l R T = germIndicator l R S := by
  rw [← germIndicator_inter, Set.inter_eq_left.mpr h]

/-- Every characteristic germ `germIndicator l R S` is idempotent. -/
theorem isIdempotentElem_germIndicator [MulZeroOneClass R] (l : Filter α) (S : Set α) :
    IsIdempotentElem (germIndicator l R S) := by
  rw [isIdempotentElem_iff, ← germIndicator_inter, Set.inter_self]

/-- Pullback compatibility of `germIndicator` with `Filter.Germ.compTendsto`. -/
@[simp]
theorem germIndicator_compTendsto [Zero R] [One R] {l : Filter α} {l' : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l l') (S : Set β) :
    (germIndicator l' R S).compTendsto f hf = germIndicator l R (f ⁻¹' S) := by
  rw [germIndicator_def, germIndicator_def, Filter.Germ.coe_compTendsto]
  rfl

/-- Pullback compatibility of `germIndicator` with `Filter.Germ.compTendstoRingHom`. -/
theorem germIndicator_compTendstoRingHom [Semiring R] {l : Filter α} {l' : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l l') (S : Set β) :
    Filter.Germ.compTendstoRingHom (R := R) f hf (germIndicator l' R S) =
      germIndicator l R (f ⁻¹' S) := by
  rw [Filter.Germ.compTendstoRingHom_apply, germIndicator_compTendsto]

/-- Postcomposition compatibility of `germIndicator` with `RingHom.mapGerm`. -/
@[simp]
theorem mapGerm_germIndicator [Semiring R] [Semiring S] (φ : R →+* S) (l : Filter α)
    (T : Set α) :
    φ.mapGerm l (germIndicator l R T) = germIndicator l S T := by
  rw [germIndicator_def, germIndicator_def, RingHom.mapGerm_coe, Filter.Germ.coe_eq]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  by_cases hx : x ∈ T <;> simp [hx]

/-- Over any nontrivial semiring without zero divisors, `(f : Filter.Germ l R)` is a
non-zero-divisor iff `{x : α | f x ≠ 0} ∈ l`. -/
theorem coe_mem_nonZeroDivisors_iff [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    (l : Filter α) (f : α → R) :
    (f : Filter.Germ l R) ∈ nonZeroDivisors (Filter.Germ l R) ↔ {x : α | f x ≠ 0} ∈ l := by
  classical
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun ⟨hleft, _⟩ ↦ ?_, fun hnz ↦ ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩⟩
  · let k : α → R := fun x ↦ if f x = 0 then (1 : R) else 0
    have hfk : (f : Filter.Germ l R) * (k : Filter.Germ l R) = 0 := by
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : f x = 0 <;> simp [k, hx]
    have hk0 : (k : Filter.Germ l R) = 0 := hleft (k : Filter.Germ l R) hfk
    rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at hk0
    filter_upwards [hk0] with x hx
    by_contra hfx0
    simp [k, hfx0] at hx
  · induction g using Filter.Germ.inductionOn with
    | h k =>
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at hg
      rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
      filter_upwards [hnz, hg] with x hfx hmul
      exact (mul_eq_zero.mp hmul).resolve_left hfx
  · induction g using Filter.Germ.inductionOn with
    | h k =>
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at hg
      rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
      filter_upwards [hnz, hg] with x hfx hmul
      exact (mul_eq_zero.mp hmul).resolve_right hfx

/-- Zero-divisor characterization in terms of the complement of the zero locus not belonging
to the filter. -/
theorem coe_notMem_nonZeroDivisors_iff [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    (l : Filter α) (f : α → R) :
    (f : Filter.Germ l R) ∉ nonZeroDivisors (Filter.Germ l R) ↔
      ({x : α | f x = 0}ᶜ) ∉ l := by
  rw [coe_mem_nonZeroDivisors_iff]
  have hcompl : ({x : α | f x = 0}ᶜ) = {x : α | f x ≠ 0} := by
    ext x
    simp
  rw [hcompl]

/-- Membership characterization for the annihilator ideal of a principal germ ideal over a
domain. -/
theorem mem_annihilator_span_coe_iff [CommRing R] [IsDomain R] (l : Filter α) (f k : α → R) :
    (k : Filter.Germ l R) ∈ Submodule.annihilator (Ideal.span {(f : Filter.Germ l R)}) ↔
      ∀ᶠ x in l, f x ≠ 0 → k x = 0 := by
  rw [Submodule.mem_annihilator]
  refine ⟨fun h ↦ ?_, fun h n hn ↦ ?_⟩
  · have hkf : (k : Filter.Germ l R) * (f : Filter.Germ l R) = 0 := by
      simpa [smul_eq_mul] using h (f : Filter.Germ l R) (Ideal.subset_span rfl)
    rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at hkf
    filter_upwards [hkf] with x hx hfx
    exact (mul_eq_zero.mp hx).resolve_right hfx
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hn
    rw [← hr, smul_eq_mul, mul_left_comm, ← mul_assoc]
    have hkf : (k : Filter.Germ l R) * (f : Filter.Germ l R) = 0 := by
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
      filter_upwards [h] with x hx
      by_cases hfx : f x = 0
      · simp [hfx]
      · simp [hx hfx]
    rw [mul_assoc, hkf, mul_zero]

/-- The annihilator of the principal ideal generated by `(f : Filter.Germ l R)` over a domain is
generated by the idempotent characteristic germ of the zero set `{x : α | f x = 0}`. -/
theorem annihilator_span_coe_eq_span_germIndicator [CommRing R] [IsDomain R] (l : Filter α)
    (f : α → R) :
    Submodule.annihilator (Ideal.span {(f : Filter.Germ l R)}) =
      Ideal.span {germIndicator l R {x : α | f x = 0}} := by
  classical
  apply le_antisymm
  · intro g hg
    induction g using Filter.Germ.inductionOn with
    | h k =>
      have hk := (mem_annihilator_span_coe_iff l f k).mp hg
      have hmul : (k : Filter.Germ l R) =
          (k : Filter.Germ l R) * germIndicator l R {x : α | f x = 0} := by
        rw [germIndicator_def, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
        filter_upwards [hk] with x hx
        by_cases hfx : f x = 0
        · simp [hfx]
        · simp [hfx, hx hfx]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, germIndicator_def,
      mem_annihilator_span_coe_iff]
    refine Filter.Eventually.of_forall fun x hfx ↦ ?_
    simp [hfx]

/-- Exact equivalence between zero-divisorship of a germ `(f : Filter.Germ l R)`, nontriviality
of the annihilator ideal of `Ideal.span {(f : Filter.Germ l R)}`, and non-membership of the
support `{x : α | f x ≠ 0}` in the filter `l`. -/
theorem germZeroDivisor_annihilator_filterSet [CommRing R] [IsDomain R] (l : Filter α)
    (f : α → R) :
    ((f : Filter.Germ l R) ∉ nonZeroDivisors (Filter.Germ l R) ↔
        Submodule.annihilator (Ideal.span {(f : Filter.Germ l R)}) ≠ ⊥) ∧
      (Submodule.annihilator (Ideal.span {(f : Filter.Germ l R)}) ≠ ⊥ ↔
        {x : α | f x ≠ 0} ∉ l) := by
  have hann : Submodule.annihilator (Ideal.span {(f : Filter.Germ l R)}) ≠ ⊥ ↔
      {x : α | f x ≠ 0} ∉ l := by
    rw [annihilator_span_coe_eq_span_germIndicator, ne_eq, Ideal.span_singleton_eq_bot,
      germIndicator_eq_zero_iff]
    have hcompl : ({x : α | f x = 0}ᶜ) = {x : α | f x ≠ 0} := by
      ext x
      simp
    rw [hcompl]
  exact ⟨(coe_mem_nonZeroDivisors_iff l f).not.trans hann.symm, hann⟩

end IdempotentsAndAnnihilators

/-! ### Section 3: Ultrafilter Germ Fields and Prime/Maximal Ideal Correspondence -/

section MaximalIdealCorrespondence

variable {α A K : Type*}

/-- Every germ ring `Filter.Germ (U : Filter α) K` of a field `K` along an ultrafilter `U` is a
field (`IsField`). -/
theorem ultrafilterGerm_field_of_fieldValues (U : Ultrafilter α) (K : Type*) [Field K] :
    IsField (Filter.Germ (U : Filter α) K) where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro g hg
    induction g using Filter.Germ.inductionOn with
    | h f =>
      have hnot : {x : α | f x = 0} ∉ U := by
        intro hmem
        apply hg
        rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
        exact hmem
      have hnz : {x : α | f x ≠ 0} ∈ U := by
        simpa [Set.compl_ofPred] using Ultrafilter.compl_mem_iff_notMem.mpr hnot
      refine ⟨((fun x ↦ (f x)⁻¹ : α → K) : Filter.Germ (U : Filter α) K), ?_⟩
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
      filter_upwards [hnz] with x hfx
      exact mul_inv_cancel₀ hfx

/-- Canonical `Field` structure on `Filter.Germ (U : Filter α) K` for an ultrafilter `U` and
a field `K` (kept as an explicit `def` rather than a global instance on `Filter.Germ`). -/
@[instance_reducible]
noncomputable def ultrafilterGermField (U : Ultrafilter α) (K : Type*) [Field K] :
    Field (Filter.Germ (U : Filter α) K) :=
  (ultrafilterGerm_field_of_fieldValues U K).toField

/-- Definitional unfolding of `ultrafilterGermField`. -/
theorem ultrafilterGermField_def (U : Ultrafilter α) (K : Type*) [Field K] :
    ultrafilterGermField U K = (ultrafilterGerm_field_of_fieldValues U K).toField := by
  rfl

/-- `Filter.Germ l K` is a field (`IsField`) iff `l` is an ultrafilter (`l.NeBot` and
`∀ S, S ∈ l ∨ Sᶜ ∈ l`). -/
theorem isField_germ_iff_isUltrafilter [Field K] (l : Filter α) :
    IsField (Filter.Germ l K) ↔ l.NeBot ∧ ∀ S : Set α, S ∈ l ∨ Sᶜ ∈ l := by
  refine ⟨fun hF ↦ ?_, fun ⟨hne, hmem⟩ ↦ ?_⟩
  · have hnt : Nontrivial (Filter.Germ l K) := hF.nontrivial
    have hne : l.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
      subst hbot
      have h01 : (0 : Filter.Germ (⊥ : Filter α) K) = 1 := by
        rw [← Filter.Germ.coe_zero, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
        exact Filter.eventually_bot
      exact zero_ne_one h01
    refine ⟨hne, fun S ↦ ?_⟩
    have hmul : germIndicator l K S * germIndicator l K Sᶜ = 0 := germIndicator_mul_compl l S
    have hdom : IsDomain (Filter.Germ l K) := hF.isDomain
    rcases mul_eq_zero.mp hmul with hS | hSc
    · exact Or.inr ((germIndicator_eq_zero_iff l S).mp hS)
    · refine Or.inl ?_
      simpa only [compl_compl] using (germIndicator_eq_zero_iff l Sᶜ).mp hSc
  · let U : Ultrafilter α :=
      Ultrafilter.ofComplNotMemIff l fun S ↦ ⟨fun hSc ↦ (hmem S).resolve_right hSc, fun hS hSc ↦
        (Filter.neBot_iff.mp hne) (Filter.empty_mem_iff_bot.mp
          (Set.inter_compl_self S ▸ Filter.inter_mem hS hSc))⟩
    have hUl : (U : Filter α) = l := rfl
    rw [← hUl]
    exact ultrafilterGerm_field_of_fieldValues U K

/-- `Filter.Germ l K` is a field iff `l` is the underlying filter of some `Ultrafilter α`. -/
theorem isField_germ_iff_exists_ultrafilter [Field K] (l : Filter α) :
    IsField (Filter.Germ l K) ↔ ∃ U : Ultrafilter α, (U : Filter α) = l := by
  rw [isField_germ_iff_isUltrafilter]
  refine ⟨fun ⟨hne, hmem⟩ ↦ ?_, fun ⟨U, hU⟩ ↦ ?_⟩
  · refine ⟨Ultrafilter.ofComplNotMemIff l fun S ↦ ⟨fun hSc ↦ (hmem S).resolve_right hSc,
      fun hS hSc ↦ (Filter.neBot_iff.mp hne) (Filter.empty_mem_iff_bot.mp
        (Set.inter_compl_self S ▸ Filter.inter_mem hS hSc))⟩, rfl⟩
  · subst hU
    exact ⟨U.neBot, fun S ↦ U.mem_or_compl_mem S⟩

/-- Every germ ring `Filter.Germ l K` over a field `K` is a domain iff it is a field. -/
theorem isDomain_germ_iff_isField [Field K] (l : Filter α) :
    IsDomain (Filter.Germ l K) ↔ IsField (Filter.Germ l K) := by
  refine ⟨fun hdom ↦ ?_, fun hF ↦ hF.isDomain⟩
  rw [isField_germ_iff_isUltrafilter]
  refine ⟨Filter.neBot_iff.mpr fun hbot ↦ ?_, fun S ↦ ?_⟩
  · subst hbot
    apply zero_ne_one (α := Filter.Germ (⊥ : Filter α) K)
    rw [← Filter.Germ.coe_zero, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
    exact Filter.eventually_bot
  · rcases mul_eq_zero.mp (germIndicator_mul_compl (R := K) l S) with hS | hSc
    · exact Or.inr ((germIndicator_eq_zero_iff l S).mp hS)
    · simpa only [compl_compl] using Or.inl ((germIndicator_eq_zero_iff l Sᶜ).mp hSc)

/-- The ideal of germs in `Filter.Germ l K` vanishing modulo an ultrafilter `U ≤ l`, defined as
the kernel of `Filter.Germ.compTendstoRingHom id hU`. -/
def germIdealOfUltrafilter {l : Filter α} (K : Type*) [Semiring K] (U : Ultrafilter α)
    (hU : (U : Filter α) ≤ l) : Ideal (Filter.Germ l K) :=
  RingHom.ker (Filter.Germ.compTendstoRingHom (R := K) id hU)

/-- Membership in `germIdealOfUltrafilter K U hU` for a coerced representative. -/
@[simp]
theorem mem_germIdealOfUltrafilter_coe [Semiring K] {l : Filter α} (U : Ultrafilter α)
    (hU : (U : Filter α) ≤ l) (f : α → K) :
    (f : Filter.Germ l K) ∈ germIdealOfUltrafilter K U hU ↔ {x : α | f x = 0} ∈ U := by
  change Filter.Germ.compTendstoRingHom (R := K) id
    (show Filter.Tendsto id (U : Filter α) l from hU) (f : Filter.Germ l K) = 0 ↔ _
  rw [Filter.Germ.compTendstoRingHom_apply, ← Filter.Germ.coe_zero,
    Filter.Germ.coe_compTendsto, Filter.Germ.coe_eq]
  rfl

/-- Characteristic-germ membership criterion for `germIdealOfUltrafilter`. -/
@[simp]
theorem germIndicator_mem_germIdealOfUltrafilter_iff [Semiring K] [Nontrivial K] {l : Filter α}
    (U : Ultrafilter α) (hU : (U : Filter α) ≤ l) (S : Set α) :
    germIndicator l K S ∈ germIdealOfUltrafilter K U hU ↔ Sᶜ ∈ U := by
  rw [germIndicator_def, mem_germIdealOfUltrafilter_coe]
  have hEq : {x : α | @ite K (x ∈ S) (Classical.propDecidable (x ∈ S)) 1 0 = 0} = Sᶜ := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hEq]

/-- Idempotent generation: `germIdealOfUltrafilter K U hU` is generated by the characteristic
idempotents `{germIndicator l K Sᶜ | S ∈ U}`. -/
theorem germIdealOfUltrafilter_eq_span_idempotents [Field K] {l : Filter α} (U : Ultrafilter α)
    (hU : (U : Filter α) ≤ l) :
    germIdealOfUltrafilter K U hU =
      Ideal.span {e : Filter.Germ l K | ∃ S ∈ U, e = germIndicator l K Sᶜ} := by
  classical
  apply le_antisymm
  · intro g hg
    induction g using Filter.Germ.inductionOn with
    | h f =>
      have hS : {x : α | f x = 0} ∈ U := (mem_germIdealOfUltrafilter_coe U hU f).mp hg
      have hmul : (f : Filter.Germ l K) =
          (f : Filter.Germ l K) * germIndicator l K {x : α | f x = 0}ᶜ := by
        rw [germIndicator_def, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
        refine Filter.Eventually.of_forall fun x ↦ ?_
        by_cases hx : f x = 0 <;> simp [hx]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨{x : α | f x = 0}, hS, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨S, hS, rfl⟩
    change germIndicator l K Sᶜ ∈ germIdealOfUltrafilter K U hU
    rw [germIndicator_mem_germIdealOfUltrafilter_iff, compl_compl]
    exact hS

/-- For every ultrafilter `U ≤ l`, `germIdealOfUltrafilter K U hU` is a maximal ideal of
`Filter.Germ l K`. -/
theorem germIdealOfUltrafilter_isMaximal [Field K] {l : Filter α} (U : Ultrafilter α)
    (hU : (U : Filter α) ≤ l) : (germIdealOfUltrafilter K U hU).IsMaximal := by
  let _ : Field (Filter.Germ (U : Filter α) K) := ultrafilterGermField U K
  have hsurj : Function.Surjective (Filter.Germ.compTendstoRingHom (R := K) id hU) :=
    compTendstoRingHom_surjective_of_isInjMod id hU (Filter.isInjMod_id (U : Filter α))
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- For every ultrafilter `U ≤ l`, `germIdealOfUltrafilter K U hU` is a prime ideal of
`Filter.Germ l K`. -/
theorem germIdealOfUltrafilter_isPrime [Field K] {l : Filter α} (U : Ultrafilter α)
    (hU : (U : Filter α) ≤ l) : (germIdealOfUltrafilter K U hU).IsPrime :=
  (germIdealOfUltrafilter_isMaximal U hU).isPrime

/-- Quotient isomorphism `(Filter.Germ l K ⧸ germIdealOfUltrafilter K U hU) ≃+* Filter.Germ U K`. -/
noncomputable def quotientGermIdealEquiv [CommRing K] {l : Filter α} (U : Ultrafilter α)
    (hU : (U : Filter α) ≤ l) :
    (Filter.Germ l K ⧸ germIdealOfUltrafilter K U hU) ≃+* Filter.Germ (U : Filter α) K :=
  RingHom.quotientKerEquivOfSurjective
    (compTendstoRingHom_surjective_of_isInjMod id hU (Filter.isInjMod_id (U : Filter α)))

/-- Application formula for `quotientGermIdealEquiv`. -/
@[simp]
theorem quotientGermIdealEquiv_apply [CommRing K] {l : Filter α} (U : Ultrafilter α)
    (hU : (U : Filter α) ≤ l) (g : Filter.Germ l K) :
    quotientGermIdealEquiv U hU (Ideal.Quotient.mk (germIdealOfUltrafilter K U hU) g) =
      g.compTendsto id hU := by
  rw [quotientGermIdealEquiv]
  exact (RingHom.quotientKerEquivOfSurjective_apply_mk _ g).trans
    (Filter.Germ.compTendstoRingHom_apply id (show Filter.Tendsto id (U : Filter α) l from hU) g)

/-- Quotient `A`-algebra isomorphism
`(Filter.Germ l K ⧸ germIdealOfUltrafilter K U hU) ≃ₐ[A] Filter.Germ U K`. -/
noncomputable def quotientGermIdealAlgEquiv (A : Type*) {K : Type*} [CommSemiring A] [CommRing K]
    [Algebra A K] {l : Filter α} (U : Ultrafilter α) (hU : (U : Filter α) ≤ l) :
    (Filter.Germ l K ⧸ germIdealOfUltrafilter K U hU) ≃ₐ[A] Filter.Germ (U : Filter α) K :=
  have hker : RingHom.ker (compTendstoAlgHom A (R := K) id hU) = germIdealOfUltrafilter K U hU := by
    ext g
    change compTendstoAlgHom A (R := K) id (show Filter.Tendsto id (U : Filter α) l from hU) g =
        0 ↔
      Filter.Germ.compTendstoRingHom (R := K) id
        (show Filter.Tendsto id (U : Filter α) l from hU) g = 0
    rw [compTendstoAlgHom_apply, Filter.Germ.compTendstoRingHom_apply]
  (Ideal.quotientEquivAlgOfEq A hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := compTendstoAlgHom A (R := K) id hU)
      (compTendstoAlgHom_surjective_of_isInjMod A id hU (Filter.isInjMod_id (U : Filter α))))

/-- Application formula for `quotientGermIdealAlgEquiv`. -/
@[simp]
theorem quotientGermIdealAlgEquiv_apply (A : Type*) {K : Type*} [CommSemiring A] [CommRing K]
    [Algebra A K] {l : Filter α} (U : Ultrafilter α) (hU : (U : Filter α) ≤ l)
    (g : Filter.Germ l K) :
    quotientGermIdealAlgEquiv A U hU (Ideal.Quotient.mk (germIdealOfUltrafilter K U hU) g) =
      g.compTendsto id hU := by
  rw [quotientGermIdealAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  exact compTendstoAlgHom_apply A id (show Filter.Tendsto id (U : Filter α) l from hU) g

/-- The ultrafilter on `α` induced by a prime ideal `P` of `Filter.Germ l K` via complementary
characteristic idempotents: `S ∈ ultrafilterOfPrimeIdeal P ↔ germIndicator l K Sᶜ ∈ P`. -/
noncomputable def ultrafilterOfPrimeIdeal {l : Filter α} {K : Type*} [Field K]
    (P : Ideal (Filter.Germ l K)) [hP : P.IsPrime] : Ultrafilter α :=
  let F : Filter α :=
    { sets := {S : Set α | germIndicator l K Sᶜ ∈ P}
      univ_sets := by
        change germIndicator l K Set.univᶜ ∈ P
        rw [Set.compl_univ, germIndicator_empty]
        exact P.zero_mem
      sets_of_superset := fun {S T} hSP hST ↦ by
        have hSP' : germIndicator l K Sᶜ ∈ P := hSP
        change germIndicator l K Tᶜ ∈ P
        rw [← germIndicator_mul_of_subset l (Set.compl_subset_compl.mpr hST)]
        exact P.mul_mem_left _ hSP'
      inter_sets := fun {S T} hSP hTP ↦ by
        have hSP' : germIndicator l K Sᶜ ∈ P := hSP
        have hTP' : germIndicator l K Tᶜ ∈ P := hTP
        change germIndicator l K (S ∩ T)ᶜ ∈ P
        have hEq : germIndicator l K (S ∩ T)ᶜ =
            germIndicator l K Sᶜ + germIndicator l K Tᶜ -
              germIndicator l K Sᶜ * germIndicator l K Tᶜ := by
          rw [germIndicator_def, germIndicator_def, germIndicator_def, ← Filter.Germ.coe_mul,
            ← Filter.Germ.coe_add, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
          refine Filter.Eventually.of_forall fun x ↦ ?_
          by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]
        rw [hEq]
        exact P.sub_mem (P.add_mem hSP' hTP') (P.mul_mem_right _ hSP') }
  Ultrafilter.ofComplNotMemIff F fun S ↦ by
    change germIndicator l K Sᶜᶜ ∉ P ↔ germIndicator l K Sᶜ ∈ P
    rw [compl_compl]
    refine ⟨fun hnot ↦ ?_, fun hSc hS ↦ ?_⟩
    · have h0 : germIndicator l K S * germIndicator l K Sᶜ ∈ P := by
        rw [germIndicator_mul_compl]
        exact P.zero_mem
      exact (hP.mem_or_mem h0).resolve_left hnot
    · have h1 : (1 : Filter.Germ l K) ∈ P := by
        rw [← germIndicator_add_compl l S]
        exact P.add_mem hS hSc
      exact hP.one_notMem h1

/-- Membership characterization for `ultrafilterOfPrimeIdeal P` via `germIndicator l K Sᶜ ∈ P`. -/
@[simp]
theorem mem_ultrafilterOfPrimeIdeal_iff [Field K] {l : Filter α}
    (P : Ideal (Filter.Germ l K)) [P.IsPrime] (S : Set α) :
    S ∈ ultrafilterOfPrimeIdeal P ↔ germIndicator l K Sᶜ ∈ P := by
  rfl

/-- Membership characterization for `ultrafilterOfPrimeIdeal P` via `germIndicator l K S ∉ P`. -/
theorem mem_ultrafilterOfPrimeIdeal_iff_notMem [Field K] {l : Filter α}
    (P : Ideal (Filter.Germ l K)) [hP : P.IsPrime] (S : Set α) :
    S ∈ ultrafilterOfPrimeIdeal P ↔ germIndicator l K S ∉ P := by
  rw [mem_ultrafilterOfPrimeIdeal_iff]
  refine ⟨fun hSc hS ↦ hP.one_notMem (germIndicator_add_compl (R := K) l S ▸ P.add_mem hS hSc),
    fun hnot ↦
      (hP.mem_or_mem (germIndicator_mul_compl (R := K) l S ▸ P.zero_mem)).resolve_left hnot⟩

/-- `ultrafilterOfPrimeIdeal P` always extends the base filter `l`. -/
theorem ultrafilterOfPrimeIdeal_le [Field K] {l : Filter α}
    (P : Ideal (Filter.Germ l K)) [P.IsPrime] :
    (ultrafilterOfPrimeIdeal P : Filter α) ≤ l := by
  intro S hS
  rw [Ultrafilter.mem_coe, mem_ultrafilterOfPrimeIdeal_iff]
  have h0 : germIndicator l K Sᶜ = 0 :=
    (germIndicator_eq_zero_iff (R := K) l Sᶜ).mpr (by simpa using hS)
  rw [h0]
  exact P.zero_mem

/-- Round-trip identity: `germIdealOfUltrafilter K (ultrafilterOfPrimeIdeal P) _ = P` for every
prime ideal `P` of `Filter.Germ l K`. -/
@[simp]
theorem germIdealOfUltrafilter_ultrafilterOfPrimeIdeal [Field K] {l : Filter α}
    (P : Ideal (Filter.Germ l K)) [P.IsPrime] :
    germIdealOfUltrafilter K (ultrafilterOfPrimeIdeal P) (ultrafilterOfPrimeIdeal_le P) = P := by
  classical
  ext g
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [mem_germIdealOfUltrafilter_coe, mem_ultrafilterOfPrimeIdeal_iff]
    let S : Set α := {x : α | f x = 0}
    let h : α → K := fun x ↦ if f x = 0 then 0 else (f x)⁻¹
    have hmul : (f : Filter.Germ l K) * (h : Filter.Germ l K) = germIndicator l K Sᶜ := by
      rw [germIndicator_def, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : f x = 0
      · simp [S, h, hx]
      · simp [S, h, hx]
    have hfac : (f : Filter.Germ l K) = (f : Filter.Germ l K) * germIndicator l K Sᶜ := by
      rw [germIndicator_def, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : f x = 0 <;> simp [S, hx]
    refine ⟨fun he ↦ ?_, fun hf ↦ ?_⟩
    · rw [hfac]
      exact P.mul_mem_left _ he
    · rw [← hmul]
      exact P.mul_mem_right _ hf

/-- Round-trip identity: `ultrafilterOfPrimeIdeal (germIdealOfUltrafilter K U hU) = U`. -/
@[simp]
theorem ultrafilterOfPrimeIdeal_germIdealOfUltrafilter [Field K] {l : Filter α}
    (U : Ultrafilter α) (hU : (U : Filter α) ≤ l) :
    let _ := germIdealOfUltrafilter_isPrime (K := K) U hU
    ultrafilterOfPrimeIdeal (germIdealOfUltrafilter K U hU) = U := by
  ext S
  rw [mem_ultrafilterOfPrimeIdeal_iff, germIndicator_mem_germIdealOfUltrafilter_iff, compl_compl]

/-- Every prime ideal of `Filter.Germ l K` (over a field `K`) is maximal. -/
theorem isPrime_iff_isMaximal_germ [Field K] {l : Filter α} (P : Ideal (Filter.Germ l K)) :
    P.IsPrime ↔ P.IsMaximal := by
  refine ⟨fun hP ↦ ?_, fun hM ↦ hM.isPrime⟩
  rw [← germIdealOfUltrafilter_ultrafilterOfPrimeIdeal (K := K) P]
  exact germIdealOfUltrafilter_isMaximal (ultrafilterOfPrimeIdeal P) (ultrafilterOfPrimeIdeal_le P)

/-- Every prime ideal of `Filter.Germ l K` is generated by its idempotent elements. -/
theorem primeIdeal_eq_span_idempotents_germ [Field K] {l : Filter α}
    (P : Ideal (Filter.Germ l K)) [P.IsPrime] :
    P = Ideal.span {e : Filter.Germ l K | IsIdempotentElem e ∧ e ∈ P} := by
  apply le_antisymm
  · conv_lhs =>
      rw [← germIdealOfUltrafilter_ultrafilterOfPrimeIdeal (K := K) P,
        germIdealOfUltrafilter_eq_span_idempotents]
    rw [Ideal.span_le]
    rintro _ ⟨S, hS, rfl⟩
    refine Ideal.subset_span ?_
    exact ⟨isIdempotentElem_germIndicator l Sᶜ, (mem_ultrafilterOfPrimeIdeal_iff P S).mp hS⟩
  · exact Ideal.span_le.mpr fun _ he ↦ he.2

/-- Injectivity of the map `U ↦ germIdealOfUltrafilter K U hU`. -/
theorem germIdealOfUltrafilter_inj [Field K] {l : Filter α} {U V : Ultrafilter α}
    (hU : (U : Filter α) ≤ l) (hV : (V : Filter α) ≤ l)
    (hEq : germIdealOfUltrafilter K U hU = germIdealOfUltrafilter K V hV) : U = V := by
  ext S
  have h1 : germIndicator l K Sᶜ ∈ germIdealOfUltrafilter K U hU ↔
      germIndicator l K Sᶜ ∈ germIdealOfUltrafilter K V hV := by rw [hEq]
  simpa [germIndicator_mem_germIdealOfUltrafilter_iff] using h1

/-- Canonical equivalence between prime ideals of `Filter.Germ l K` and ultrafilters extending
`l`. -/
noncomputable def primeIdealEquivUltrafilterExtension (l : Filter α) (K : Type*) [Field K] :
    {P : Ideal (Filter.Germ l K) // P.IsPrime} ≃ {U : Ultrafilter α // (U : Filter α) ≤ l} where
  toFun P :=
    let _ := P.2
    ⟨ultrafilterOfPrimeIdeal P.1, ultrafilterOfPrimeIdeal_le P.1⟩
  invFun U := ⟨germIdealOfUltrafilter K U.1 U.2, germIdealOfUltrafilter_isPrime U.1 U.2⟩
  left_inv P := by
    let _ := P.2
    exact Subtype.ext (germIdealOfUltrafilter_ultrafilterOfPrimeIdeal P.1)
  right_inv U := by
    exact Subtype.ext (ultrafilterOfPrimeIdeal_germIdealOfUltrafilter U.1 U.2)

/-- Forward evaluation of `primeIdealEquivUltrafilterExtension`. -/
theorem primeIdealEquivUltrafilterExtension_apply (l : Filter α) (K : Type*) [Field K]
    (P : {P : Ideal (Filter.Germ l K) // P.IsPrime}) :
    primeIdealEquivUltrafilterExtension l K P =
      let _ := P.2
      ⟨ultrafilterOfPrimeIdeal P.1, ultrafilterOfPrimeIdeal_le P.1⟩ := by
  rfl

/-- Inverse evaluation of `primeIdealEquivUltrafilterExtension`. -/
theorem primeIdealEquivUltrafilterExtension_symm_apply (l : Filter α) (K : Type*) [Field K]
    (U : {U : Ultrafilter α // (U : Filter α) ≤ l}) :
    (primeIdealEquivUltrafilterExtension l K).symm U =
      ⟨germIdealOfUltrafilter K U.1 U.2, germIdealOfUltrafilter_isPrime U.1 U.2⟩ := by
  rfl

/-- Canonical equivalence between maximal ideals of `Filter.Germ l K` and ultrafilters extending
`l`. -/
noncomputable def maximalIdealEquivUltrafilterExtension (l : Filter α) (K : Type*) [Field K] :
    {M : Ideal (Filter.Germ l K) // M.IsMaximal} ≃ {U : Ultrafilter α // (U : Filter α) ≤ l} where
  toFun M :=
    let _ := M.2.isPrime
    ⟨ultrafilterOfPrimeIdeal M.1, ultrafilterOfPrimeIdeal_le M.1⟩
  invFun U := ⟨germIdealOfUltrafilter K U.1 U.2, germIdealOfUltrafilter_isMaximal U.1 U.2⟩
  left_inv M := by
    let _ := M.2.isPrime
    exact Subtype.ext (germIdealOfUltrafilter_ultrafilterOfPrimeIdeal M.1)
  right_inv U := by
    exact Subtype.ext (ultrafilterOfPrimeIdeal_germIdealOfUltrafilter U.1 U.2)

/-- Forward evaluation of `maximalIdealEquivUltrafilterExtension`. -/
theorem maximalIdealEquivUltrafilterExtension_apply (l : Filter α) (K : Type*) [Field K]
    (M : {M : Ideal (Filter.Germ l K) // M.IsMaximal}) :
    maximalIdealEquivUltrafilterExtension l K M =
      let _ := M.2.isPrime
      ⟨ultrafilterOfPrimeIdeal M.1, ultrafilterOfPrimeIdeal_le M.1⟩ := by
  rfl

/-- Inverse evaluation of `maximalIdealEquivUltrafilterExtension`. -/
theorem maximalIdealEquivUltrafilterExtension_symm_apply (l : Filter α) (K : Type*) [Field K]
    (U : {U : Ultrafilter α // (U : Filter α) ≤ l}) :
    (maximalIdealEquivUltrafilterExtension l K).symm U =
      ⟨germIdealOfUltrafilter K U.1 U.2, germIdealOfUltrafilter_isMaximal U.1 U.2⟩ := by
  rfl

end MaximalIdealCorrespondence

/-! ### Section 4: Rudin–Keisler Isomorphism Invariance of Ultrapower Germ Algebras -/

section RudinKeislerInvariance

variable {α β R S A : Type*}

/-- Canonical `RingEquiv` induced by `Filter.Germ.compTendstoRingHom` when `Filter.map π lc = l`
and `lc.IsInjMod π`. -/
noncomputable def compTendstoRingEquivOfMapEqOfIsInjMod [Semiring R] {l : Filter α}
    {lc : Filter β} (π : β → α) (hTendsto : Filter.Tendsto π lc l) (hmap : Filter.map π lc = l)
    (hπ : lc.IsInjMod π) : Filter.Germ l R ≃+* Filter.Germ lc R :=
  RingEquiv.ofBijective (Filter.Germ.compTendstoRingHom (R := R) π hTendsto)
    (compTendstoRingHom_bijective_of_map_eq_of_isInjMod π hTendsto hmap hπ)

/-- Application formula for `compTendstoRingEquivOfMapEqOfIsInjMod`. -/
@[simp]
theorem compTendstoRingEquivOfMapEqOfIsInjMod_apply [Semiring R] {l : Filter α}
    {lc : Filter β} (π : β → α) (hTendsto : Filter.Tendsto π lc l) (hmap : Filter.map π lc = l)
    (hπ : lc.IsInjMod π) (s : Filter.Germ l R) :
    compTendstoRingEquivOfMapEqOfIsInjMod (R := R) π hTendsto hmap hπ s =
      s.compTendsto π hTendsto := by
  simp [compTendstoRingEquivOfMapEqOfIsInjMod]

/-- Underlying ring homomorphism of `compTendstoRingEquivOfMapEqOfIsInjMod`. -/
@[simp]
theorem compTendstoRingEquivOfMapEqOfIsInjMod_toRingHom [Semiring R] {l : Filter α}
    {lc : Filter β} (π : β → α) (hTendsto : Filter.Tendsto π lc l) (hmap : Filter.map π lc = l)
    (hπ : lc.IsInjMod π) :
    (compTendstoRingEquivOfMapEqOfIsInjMod (R := R) π hTendsto hmap hπ :
      Filter.Germ l R →+* Filter.Germ lc R) = Filter.Germ.compTendstoRingHom π hTendsto := by
  ext s
  induction s using Filter.Germ.inductionOn with
  | h u =>
    simp

/-- Canonical `A`-algebra equivalence induced by `compTendstoAlgHom` when `Filter.map π lc = l`
and `lc.IsInjMod π`. -/
noncomputable def compTendstoAlgEquivOfMapEqOfIsInjMod (A : Type*) {R : Type*} [CommSemiring A]
    [Semiring R] [Algebra A R] {l : Filter α} {lc : Filter β} (π : β → α)
    (hTendsto : Filter.Tendsto π lc l) (hmap : Filter.map π lc = l) (hπ : lc.IsInjMod π) :
    Filter.Germ l R ≃ₐ[A] Filter.Germ lc R :=
  AlgEquiv.ofBijective (compTendstoAlgHom A (R := R) π hTendsto)
    (compTendstoAlgHom_bijective_of_map_eq_of_isInjMod A π hTendsto hmap hπ)

/-- Application formula for `compTendstoAlgEquivOfMapEqOfIsInjMod`. -/
@[simp]
theorem compTendstoAlgEquivOfMapEqOfIsInjMod_apply (A : Type*) {R : Type*} [CommSemiring A]
    [Semiring R] [Algebra A R] {l : Filter α} {lc : Filter β} (π : β → α)
    (hTendsto : Filter.Tendsto π lc l) (hmap : Filter.map π lc = l) (hπ : lc.IsInjMod π)
    (s : Filter.Germ l R) :
    compTendstoAlgEquivOfMapEqOfIsInjMod A (R := R) π hTendsto hmap hπ s =
      s.compTendsto π hTendsto := by
  simp [compTendstoAlgEquivOfMapEqOfIsInjMod]

/-- Rudin–Keisler isomorphism invariance of ultrafilter germ rings: given a Rudin–Keisler
equivalence map `π : β → α` with `Filter.Tendsto π V U` and `(V : Filter β).IsInjMod π`,
`Filter.Germ.compTendstoRingHom π hTendsto` promotes to a ring isomorphism. -/
noncomputable def rudinKeislerCompTendstoRingIso [Semiring R] {U : Ultrafilter α}
    {V : Ultrafilter β} (π : β → α)
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) :
    Filter.Germ (U : Filter α) R ≃+* Filter.Germ (V : Filter β) R :=
  have hmap : Filter.map π (V : Filter β) = (U : Filter α) := by
    rw [← Ultrafilter.coe_map]
    exact congrArg Ultrafilter.toFilter (Ultrafilter.eq_of_le (by
      rw [Ultrafilter.coe_map]
      exact hTendsto))
  compTendstoRingEquivOfMapEqOfIsInjMod π hTendsto hmap hπ

/-- Application formula for `rudinKeislerCompTendstoRingIso`. -/
@[simp]
theorem rudinKeislerCompTendstoRingIso_apply [Semiring R] {U : Ultrafilter α}
    {V : Ultrafilter β} (π : β → α)
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) (g : Filter.Germ (U : Filter α) R) :
    rudinKeislerCompTendstoRingIso π hTendsto hπ g = g.compTendsto π hTendsto := by
  simp [rudinKeislerCompTendstoRingIso, compTendstoRingEquivOfMapEqOfIsInjMod]

/-- Underlying `RingHom` of `rudinKeislerCompTendstoRingIso`. -/
theorem rudinKeislerCompTendstoRingIso_toRingHom [Semiring R] {U : Ultrafilter α}
    {V : Ultrafilter β} (π : β → α)
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) :
    (rudinKeislerCompTendstoRingIso (R := R) π hTendsto hπ :
      Filter.Germ (U : Filter α) R →+* Filter.Germ (V : Filter β) R) =
      Filter.Germ.compTendstoRingHom π hTendsto := by
  ext s
  simp

/-- Rudin–Keisler isomorphism theorem for `Filter.Germ.compTendstoRingHom`: given a
Rudin–Keisler equivalence map `π : β → α` with `Filter.Tendsto π V U` and
`(V : Filter β).IsInjMod π`, `Filter.Germ.compTendstoRingHom π hTendsto` is the underlying ring
homomorphism of a ring isomorphism. -/
theorem rudinKeisler_compTendstoRingHom_iso [Semiring R] {U : Ultrafilter α}
    {V : Ultrafilter β} (π : β → α)
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) :
    ∃ e : Filter.Germ (U : Filter α) R ≃+* Filter.Germ (V : Filter β) R,
      (e : Filter.Germ (U : Filter α) R →+* Filter.Germ (V : Filter β) R) =
        Filter.Germ.compTendstoRingHom π hTendsto :=
  ⟨rudinKeislerCompTendstoRingIso π hTendsto hπ,
    rudinKeislerCompTendstoRingIso_toRingHom π hTendsto hπ⟩

/-- Rudin–Keisler isomorphism invariance of ultrafilter germ `A`-algebras. -/
noncomputable def rudinKeislerCompTendstoAlgIso (A : Type*) {R : Type*} [CommSemiring A]
    [Semiring R] [Algebra A R] {U : Ultrafilter α} {V : Ultrafilter β} (π : β → α)
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) :
    Filter.Germ (U : Filter α) R ≃ₐ[A] Filter.Germ (V : Filter β) R :=
  have hmap : Filter.map π (V : Filter β) = (U : Filter α) := by
    rw [← Ultrafilter.coe_map]
    exact congrArg Ultrafilter.toFilter (Ultrafilter.eq_of_le (by
      rw [Ultrafilter.coe_map]
      exact hTendsto))
  compTendstoAlgEquivOfMapEqOfIsInjMod A π hTendsto hmap hπ

/-- Application formula for `rudinKeislerCompTendstoAlgIso`. -/
@[simp]
theorem rudinKeislerCompTendstoAlgIso_apply (A : Type*) {R : Type*} [CommSemiring A]
    [Semiring R] [Algebra A R] {U : Ultrafilter α} {V : Ultrafilter β} (π : β → α)
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) (g : Filter.Germ (U : Filter α) R) :
    rudinKeislerCompTendstoAlgIso A π hTendsto hπ g = g.compTendsto π hTendsto := by
  simp [rudinKeislerCompTendstoAlgIso, compTendstoAlgEquivOfMapEqOfIsInjMod]

/-- Naturality of `rudinKeislerCompTendstoRingIso` with respect to `RingHom.mapGerm`. -/
theorem mapGerm_rudinKeisler_iso_comm [Semiring R] [Semiring S] (φ : R →+* S)
    {U : Ultrafilter α} {V : Ultrafilter β} (π : β → α)
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) (g : Filter.Germ (U : Filter α) R) :
    φ.mapGerm (V : Filter β) (rudinKeislerCompTendstoRingIso π hTendsto hπ g) =
      rudinKeislerCompTendstoRingIso π hTendsto hπ (φ.mapGerm (U : Filter α) g) := by
  induction g using Filter.Germ.inductionOn with
  | h u =>
    rw [rudinKeislerCompTendstoRingIso_apply, RingHom.mapGerm_coe,
      Filter.Germ.coe_compTendsto, rudinKeislerCompTendstoRingIso_apply,
      Filter.Germ.coe_compTendsto, RingHom.mapGerm_coe]
    rfl

/-- Rudin–Keisler equivalent ultrafilters have isomorphic germ rings. -/
theorem rudinKeislerEquiv_nonempty_ringEquiv {U : Ultrafilter α} {V : Ultrafilter β}
    (R : Type*) [Semiring R] (h : U.RudinKeislerEquiv V) :
    Nonempty (Filter.Germ (U : Filter α) R ≃+* Filter.Germ (V : Filter β) R) := by
  obtain ⟨π, hπ, hmap⟩ := Ultrafilter.rudinKeislerEquiv_iff_exists_isInjMod.mp h
  have hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α) := by
    rw [Filter.Tendsto, ← Ultrafilter.coe_map, hmap]
  exact ⟨rudinKeislerCompTendstoRingIso π hTendsto hπ⟩

/-- Rudin–Keisler equivalent ultrafilters have isomorphic germ `A`-algebras. -/
theorem rudinKeislerEquiv_nonempty_algEquiv (A R : Type*) [CommSemiring A] [Semiring R]
    [Algebra A R] {U : Ultrafilter α} {V : Ultrafilter β} (h : U.RudinKeislerEquiv V) :
    Nonempty (Filter.Germ (U : Filter α) R ≃ₐ[A] Filter.Germ (V : Filter β) R) := by
  obtain ⟨π, hπ, hmap⟩ := Ultrafilter.rudinKeislerEquiv_iff_exists_isInjMod.mp h
  have hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α) := by
    rw [Filter.Tendsto, ← Ultrafilter.coe_map, hmap]
  exact ⟨rudinKeislerCompTendstoAlgIso A π hTendsto hπ⟩

/-- Rudin–Keisler reducibility `U ≤_RK V` induces an injective `A`-algebra embedding from
`Filter.Germ (U : Filter α) R` into `Filter.Germ (V : Filter β) R`. -/
theorem rudinKeislerLe_exists_injective_algHom (A R : Type*) [CommSemiring A] [Semiring R]
    [Algebra A R] {U : Ultrafilter α} {V : Ultrafilter β} (h : U.RudinKeislerLe V) :
    ∃ Φ : Filter.Germ (U : Filter α) R →ₐ[A] Filter.Germ (V : Filter β) R,
      Function.Injective Φ := by
  obtain ⟨π, hmap⟩ := Ultrafilter.rudinKeislerLe_iff.mp h
  have hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α) := by
    rw [Filter.Tendsto, ← Ultrafilter.coe_map, hmap]
  refine ⟨compTendstoAlgHom A π hTendsto, fun g₁ g₂ hEq ↦ ?_⟩
  apply compTendstoRingHom_injective_of_map_eq (R := R) π hTendsto
    (by rw [← Ultrafilter.coe_map, hmap])
  simpa using hEq

end RudinKeislerInvariance

/-! ### Section 5: Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness for `ultrafilterGerm_field_of_fieldValues`: the germ ring at
`Filter.hyperfilter ℕ` with values in `ℚ` is a field. -/
private theorem isField_germ_hyperfilter_rat :
    IsField (Filter.Germ ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ℚ) :=
  ultrafilterGerm_field_of_fieldValues (Filter.hyperfilter ℕ) ℚ

/-- Negative witness: `Filter.Germ (Filter.cofinite : Filter ℕ) ℚ` is not a field because
`Filter.cofinite` is not an ultrafilter. -/
private theorem not_isField_germ_cofinite_rat :
    ¬ IsField (Filter.Germ (Filter.cofinite : Filter ℕ) ℚ) := by
  intro hF
  have h := (isField_germ_iff_isUltrafilter (K := ℚ) (Filter.cofinite : Filter ℕ)).1 hF
  rcases h.2 {n : ℕ | Even n} with hEven | hOdd
  · rw [Filter.mem_cofinite] at hEven
    have hinf : ({n : ℕ | Even n}ᶜ : Set ℕ).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
        (fun k j hkj ↦ by dsimp only at hkj; omega) fun k ↦ ?_
      change ¬ Even (2 * k + 1)
      rw [Nat.not_even_iff_odd]
      exact ⟨k, by omega⟩
    exact hinf hEven
  · rw [Filter.mem_cofinite] at hOdd
    have hinf : ({n : ℕ | Even n}ᶜᶜ : Set ℕ).Infinite := by
      rw [compl_compl]
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
        (fun k j hkj ↦ by dsimp only at hkj; omega) fun k ↦ ?_
      exact (⟨k, by omega⟩ : Even (2 * k))
    exact hinf hOdd

/-- Negative witness for zero-divisors: the even-parity indicator in
`Filter.Germ (Filter.cofinite : Filter ℕ) ℚ` is a zero-divisor with nontrivial annihilator. -/
private theorem germZeroDivisor_even_cofinite_rat :
    (germIndicator (Filter.cofinite : Filter ℕ) ℚ {n : ℕ | Even n} ∉
      nonZeroDivisors (Filter.Germ (Filter.cofinite : Filter ℕ) ℚ)) ∧
    (Submodule.annihilator
      (Ideal.span {germIndicator (Filter.cofinite : Filter ℕ) ℚ {n : ℕ | Even n}}) ≠ ⊥) := by
  rw [germIndicator_def]
  have hnotmem : {x : ℕ | @ite ℚ (x ∈ {n : ℕ | Even n})
      (Classical.propDecidable _) 1 0 ≠ 0} ∉ (Filter.cofinite : Filter ℕ) := by
    intro hmem
    rw [Filter.mem_cofinite] at hmem
    have hinf : ({x : ℕ | @ite ℚ (x ∈ {n : ℕ | Even n})
        (Classical.propDecidable _) 1 0 ≠ 0}ᶜ : Set ℕ).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
        (fun k j hkj ↦ by dsimp only at hkj; omega) fun k ↦ ?_
      have hne : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, by omega⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
      simp [hne]
    exact hinf hmem
  exact ⟨((germZeroDivisor_annihilator_filterSet (Filter.cofinite : Filter ℕ) _).1.trans
      (germZeroDivisor_annihilator_filterSet (Filter.cofinite : Filter ℕ) _).2).mpr hnotmem,
    (germZeroDivisor_annihilator_filterSet (Filter.cofinite : Filter ℕ) _).2.mpr hnotmem⟩

/-- Non-vacuity witness for `maximalIdealEquivUltrafilterExtension`:
`Filter.Germ Filter.cofinite ℚ` admits at least two distinct maximal ideals corresponding to
ultrafilters concentrated on even and odd naturals. -/
private theorem exists_distinct_maximalIdeals_germ_cofinite_rat :
    ∃ M₀ M₁ : Ideal (Filter.Germ (Filter.cofinite : Filter ℕ) ℚ),
      M₀.IsMaximal ∧ M₁.IsMaximal ∧ M₀ ≠ M₁ := by
  have hnb₀ : ((Filter.cofinite : Filter ℕ) ⊓ Filter.principal {n : ℕ | Even n}).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    rw [Filter.mem_cofinite] at hS
    have hinf : ({n : ℕ | Even n} : Set ℕ).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
        (fun k j hkj ↦ by dsimp only at hkj; omega) fun k ↦ (⟨k, by omega⟩ : Even (2 * k))
    obtain ⟨n, hnE, hnS⟩ := (hinf.sdiff hS).nonempty
    exact ⟨n, by simpa using hnS, hnE⟩
  have hnb₁ : ((Filter.cofinite : Filter ℕ) ⊓ Filter.principal {n : ℕ | Odd n}).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    rw [Filter.mem_cofinite] at hS
    have hinf : ({n : ℕ | Odd n} : Set ℕ).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
        (fun k j hkj ↦ by dsimp only at hkj; omega) fun k ↦ (⟨k, by omega⟩ : Odd (2 * k + 1))
    obtain ⟨n, hnO, hnS⟩ := (hinf.sdiff hS).nonempty
    exact ⟨n, by simpa using hnS, hnO⟩
  obtain ⟨U₀, hU₀⟩ := Ultrafilter.exists_le ((Filter.cofinite : Filter ℕ) ⊓
    Filter.principal {n : ℕ | Even n})
  obtain ⟨U₁, hU₁⟩ := Ultrafilter.exists_le ((Filter.cofinite : Filter ℕ) ⊓
    Filter.principal {n : ℕ | Odd n})
  have hU₀_cof : (U₀ : Filter ℕ) ≤ Filter.cofinite := hU₀.trans inf_le_left
  have hU₁_cof : (U₁ : Filter ℕ) ≤ Filter.cofinite := hU₁.trans inf_le_left
  have hU₀_even : {n : ℕ | Even n} ∈ U₀ :=
    hU₀ (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have hU₁_odd : {n : ℕ | Odd n} ∈ U₁ :=
    hU₁ (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have hneU : U₀ ≠ U₁ := by
    intro hEq
    subst hEq
    have hmem : ({n : ℕ | Even n} ∩ {n : ℕ | Odd n}) ∈ U₀ := Filter.inter_mem hU₀_even hU₁_odd
    have hempty : ({n : ℕ | Even n} ∩ {n : ℕ | Odd n}) = ∅ := by
      ext n
      simp
    rw [hempty] at hmem
    exact Ultrafilter.empty_notMem hmem
  refine ⟨germIdealOfUltrafilter ℚ U₀ hU₀_cof, germIdealOfUltrafilter ℚ U₁ hU₁_cof,
    germIdealOfUltrafilter_isMaximal U₀ hU₀_cof, germIdealOfUltrafilter_isMaximal U₁ hU₁_cof, ?_⟩
  intro hEq
  exact hneU (germIdealOfUltrafilter_inj hU₀_cof hU₁_cof hEq)

/-- Concrete witness for `rudinKeislerCompTendstoAlgIso`: swapping `0` and `1` induces a
`ℚ`-algebra isomorphism between the germ algebras at `pure 0` and `pure 1`. -/
private theorem nonempty_algEquiv_pure_zero_one_rat :
    Nonempty (Filter.Germ ((pure 0 : Ultrafilter ℕ) : Filter ℕ) ℚ ≃ₐ[ℚ]
      Filter.Germ ((pure 1 : Ultrafilter ℕ) : Filter ℕ) ℚ) :=
  rudinKeislerEquiv_nonempty_algEquiv ℚ ℚ Ultrafilter.rudinKeislerEquiv_pure_zero_one

end Witnesses

end PaperLib.Order.Filter
