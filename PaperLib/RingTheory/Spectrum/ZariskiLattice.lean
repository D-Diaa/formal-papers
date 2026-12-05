module

public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.LatticeIntervals
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import PaperLib.RingTheory.Spectrum.Constructible

/-!
# The Pointfree Zariski Lattice and Joyal Supports

This module develops the constructive, pointfree theory of the Zariski lattice $\mathcal{L}(R)$ of
a commutative semiring $R$ via Joyal supports and Español's small list-quotient presentation,
together with its localization-away downset isomorphism and its classical comparison with compact
open subsets of $\mathrm{Spec}(R)$.

## Main declarations

* `Ring.IsJoyalSupport`, `Ring.JoyalSupport`, `Ring.IsJoyalSupport.le_finset_sup_of_mem_span`,
  `Ring.IsJoyalSupport.le_finset_sup_of_mem_radical_span`.
* `Ring.ZariskiLattice`, `Ring.ZariskiLattice.ofList`, `Ring.ZariskiLattice.basic`,
  `Ring.ZariskiLattice.ofFin`, `Ring.ZariskiLattice.radicalIdeal`,
  `Ring.ZariskiLattice.ofList_eq_ofList_iff`, `Ring.ZariskiLattice.exists_fin_sup_basic`.
* `Ring.ZariskiLattice.basicSupport`, `Ring.ZariskiLattice.lift`, `Ring.ZariskiLattice.liftEquiv`,
  `Ring.ZariskiLattice.map`, `Ring.ZariskiLattice.congrRingEquiv`.
* `Ring.ZariskiLattice.basic_le_basic_iff_mem_radical`,
  `Ring.ZariskiLattice.basic_le_basic_iff_isUnit_algebraMap`,
  `Ring.ZariskiLattice.finset_sup_basic_eq_top_iff`, `Ring.ZariskiLattice.awaySupport`,
  `Ring.ZariskiLattice.awayToIic`, `Ring.ZariskiLattice.coe_awayToIic_map_algebraMap`,
  `Ring.ZariskiLattice.awayOrderIsoIic`.
* `PrimeSpectrum.comapCompactOpens`, `Ring.ZariskiLattice.orderIsoCompactOpens`.

## Source correspondence

* Literature: Joyal (1975); Español (1983); Johnstone, *Stone Spaces* (1982), Section V.3
  (`\label{sec:zariski-lattice}`).
* `\label{def:zariski-lattice-joyal-support}`: `Ring.IsJoyalSupport`, `Ring.JoyalSupport`.
* `\label{prop:zariski-lattice-joyal-span}`: `Ring.IsJoyalSupport.map_pow_succ`,
  `Ring.IsJoyalSupport.le_finset_sup_of_mem_span`,
  `Ring.IsJoyalSupport.le_finset_sup_of_mem_radical_span`,
  `Ring.IsJoyalSupport.le_foldr_of_mem_radical_span`, `Ring.IsJoyalSupport.map_neg`.
* `\label{def:zariski-lattice-espanol}`: `Ring.ZariskiLattice`, `Ring.ZariskiLattice.ofList`,
  `Ring.ZariskiLattice.basic`, `Ring.ZariskiLattice.ofFin`, `Ring.ZariskiLattice.radicalIdeal`.
* `\label{thm:zariski-lattice-distrib}`: `Ring.ZariskiLattice.ofList_eq_ofList_iff`,
  `Ring.ZariskiLattice.instDistribLattice`, `Ring.ZariskiLattice.instBoundedOrder`,
  `Ring.ZariskiLattice.exists_fin_sup_basic`, `Ring.ZariskiLattice.subsingleton_iff`.
* `\label{thm:zariski-lattice-universal}`: `Ring.ZariskiLattice.basicSupport`,
  `Ring.ZariskiLattice.lift`, `Ring.ZariskiLattice.hom_ext`, `Ring.ZariskiLattice.liftEquiv`,
  `Ring.ZariskiLattice.map`, `Ring.ZariskiLattice.congrRingEquiv`.
* `\label{thm:zariski-lattice-localization}`:
  `Ring.ZariskiLattice.basic_le_basic_iff_mem_radical`,
  `Ring.ZariskiLattice.basic_le_basic_iff_isUnit_algebraMap`,
  `Ring.ZariskiLattice.finset_sup_basic_eq_top_iff`, `Ring.ZariskiLattice.awaySupport`,
  `Ring.ZariskiLattice.awayToIic`, `Ring.ZariskiLattice.coe_awayToIic_map_algebraMap`,
  `Ring.ZariskiLattice.awayOrderIsoIic`.
* `\label{thm:zariski-lattice-compact-opens}`: `PrimeSpectrum.comapCompactOpens`,
  `Ring.ZariskiLattice.orderIsoCompactOpens`, `Ring.ZariskiLattice.orderIsoCompactOpens_map`,
  `Ring.ZariskiLattice.basic_two_int_ne_top`, `Ring.ZariskiLattice.basic_two_int_ne_bot`,
  `Ring.ZariskiLattice.basic_two_sup_basic_three_int`,
  `Ring.ZariskiLattice.basic_six_int_eq_inf`.
-/

@[expose] public section

universe u v w

namespace Ring

/-! ### 1. Joyal Supports -/

section IsJoyalSupportSemiring

variable {R : Type u} [CommSemiring R] {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- A *Joyal support* `d : R → L` into a bounded distributive lattice sends `1 ↦ ⊤`, `0 ↦ ⊥`,
turns products into binary meets, and satisfies `d (f + g) ≤ d f ⊔ d g`. -/
def IsJoyalSupport (d : R → L) : Prop :=
  (d 1 = ⊤ ∧ d 0 = ⊥) ∧ (∀ f g : R, d (f * g) = d f ⊓ d g) ∧
    (∀ f g : R, d (f + g) ≤ d f ⊔ d g)

theorem isJoyalSupport_iff {d : R → L} :
    IsJoyalSupport d ↔ (d 1 = ⊤ ∧ d 0 = ⊥) ∧ (∀ f g : R, d (f * g) = d f ⊓ d g) ∧
      (∀ f g : R, d (f + g) ≤ d f ⊔ d g) := Iff.rfl

namespace IsJoyalSupport

theorem map_one {d : R → L} (hd : IsJoyalSupport d) : d 1 = ⊤ := hd.1.1

theorem map_zero {d : R → L} (hd : IsJoyalSupport d) : d 0 = ⊥ := hd.1.2

theorem map_mul {d : R → L} (hd : IsJoyalSupport d) (f g : R) : d (f * g) = d f ⊓ d g :=
  hd.2.1 f g

theorem map_add_le {d : R → L} (hd : IsJoyalSupport d) (f g : R) : d (f + g) ≤ d f ⊔ d g :=
  hd.2.2 f g

theorem map_mul_left_le {d : R → L} (hd : IsJoyalSupport d) (r f : R) : d (r * f) ≤ d f :=
  (hd.map_mul r f).trans_le inf_le_right

theorem map_mul_right_le {d : R → L} (hd : IsJoyalSupport d) (f r : R) : d (f * r) ≤ d f :=
  (hd.map_mul f r).trans_le inf_le_left

/-- Every unit of `R` has top Joyal support. -/
theorem eq_top_of_isUnit {d : R → L} (hd : IsJoyalSupport d) {u : R} (hu : IsUnit u) :
    d u = ⊤ := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  exact eq_top_iff.mpr <| hd.map_one.symm.trans_le <| hv ▸ hd.map_mul_right_le u v

/-- Positive powers preserve Joyal supports: `d (f ^ (n + 1)) = d f`. -/
theorem map_pow_succ {d : R → L} (hd : IsJoyalSupport d) (f : R) (n : ℕ) :
    d (f ^ (n + 1)) = d f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hd.map_mul, ih, inf_idem]

/-- Any upper bound on the Joyal supports of `s` bounds `d` on `Ideal.span s`. -/
theorem le_of_mem_span {d : R → L} (hd : IsJoyalSupport d) {s : Set R} {b : L}
    (hs : ∀ x ∈ s, d x ≤ b) {a : R} (ha : a ∈ Ideal.span s) : d a ≤ b := by
  refine Submodule.span_induction hs (by simp [hd.map_zero]) ?_ ?_ ha
  · intro x y _ _ hx hy; exact (hd.map_add_le x y).trans (sup_le hx hy)
  · intro r x _ hx; exact (hd.map_mul_left_le r x).trans hx

/-- Any upper bound on the Joyal supports of `s` bounds `d` on `(Ideal.span s).radical`. -/
theorem le_of_mem_radical_span {d : R → L} (hd : IsJoyalSupport d) {s : Set R} {b : L}
    (hs : ∀ x ∈ s, d x ≤ b) {a : R} (ha : a ∈ (Ideal.span s).radical) : d a ≤ b := by
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp ha
  rw [← hd.map_pow_succ a k, pow_succ]
  exact hd.le_of_mem_span hs ((Ideal.span s).mul_mem_right a hk)

/-- If `a ∈ Ideal.span (g '' s)`, then `d a ≤ s.sup (d ∘ g)`. -/
theorem le_finset_sup_of_mem_span {d : R → L} (hd : IsJoyalSupport d) {ι : Type*} (s : Finset ι)
    (g : ι → R) {a : R} (ha : a ∈ Ideal.span (g '' (s : Set ι))) :
    d a ≤ s.sup (fun i ↦ d (g i)) :=
  hd.le_of_mem_span (by rintro _ ⟨i, hi, rfl⟩; exact Finset.le_sup (f := fun j ↦ d (g j)) hi) ha

/-- If `a ∈ (Ideal.span (g '' s)).radical`, then `d a ≤ s.sup (d ∘ g)`. -/
theorem le_finset_sup_of_mem_radical_span {d : R → L} (hd : IsJoyalSupport d) {ι : Type*}
    (s : Finset ι) (g : ι → R) {a : R} (ha : a ∈ (Ideal.span (g '' (s : Set ι))).radical) :
    d a ≤ s.sup (fun i ↦ d (g i)) :=
  hd.le_of_mem_radical_span
    (by rintro _ ⟨i, hi, rfl⟩; exact Finset.le_sup (f := fun j ↦ d (g j)) hi) ha

/-- List-fold domination on the radical of the ideal spanned by the entries of a list. -/
theorem le_foldr_of_mem_radical_span {d : R → L} (hd : IsJoyalSupport d) (l : List R) {a : R}
    (ha : a ∈ (Ideal.span {x : R | x ∈ l}).radical) :
    d a ≤ l.foldr (fun x acc ↦ d x ⊔ acc) ⊥ := by
  have hmem : ∀ m : List R, ∀ x ∈ m, d x ≤ m.foldr (fun y acc ↦ d y ⊔ acc) ⊥ := fun m ↦ by
    induction m with
    | nil => intro _ hx; cases hx
    | cons y tl ih =>
      intro x hx; rcases List.mem_cons.mp hx with rfl | htl
      · exact le_sup_left
      · exact (ih x htl).trans le_sup_right
  exact hd.le_of_mem_radical_span (hmem l) ha

/-- Precomposing a Joyal support with a semiring homomorphism yields a Joyal support. -/
theorem comp_ringHom {S : Type w} [CommSemiring S] {d : R → L} (hd : IsJoyalSupport d)
    (φ : S →+* R) : IsJoyalSupport (d ∘ φ) :=
  ⟨⟨by simp [hd.map_one], by simp [hd.map_zero]⟩, fun _ _ ↦ by simp [hd.map_mul],
    fun f g ↦ by simpa using hd.map_add_le (φ f) (φ g)⟩

/-- Postcomposing a Joyal support with a bounded lattice homomorphism yields a Joyal support. -/
theorem comp_boundedLatticeHom {M : Type w} [DistribLattice M] [BoundedOrder M] {d : R → L}
    (hd : IsJoyalSupport d) (ψ : BoundedLatticeHom L M) : IsJoyalSupport (ψ ∘ d) :=
  ⟨⟨by simp [hd.map_one], by simp [hd.map_zero]⟩, fun _ _ ↦ by simp [hd.map_mul, map_inf],
    fun f g ↦ (OrderHomClass.mono ψ (hd.map_add_le f g)).trans_eq (map_sup ψ _ _)⟩

end IsJoyalSupport

end IsJoyalSupportSemiring

/-- Over a commutative ring, Joyal supports are invariant under negation. -/
theorem IsJoyalSupport.map_neg {R : Type u} [CommRing R] {L : Type v} [DistribLattice L]
    [BoundedOrder L] {d : R → L} (hd : IsJoyalSupport d) (f : R) : d (-f) = d f := by
  rw [neg_eq_neg_one_mul, hd.map_mul, hd.eq_top_of_isUnit isUnit_neg_one, top_inf_eq]

/-- Bundled Joyal support from `R` to a bounded distributive lattice `L`. -/
@[ext]
structure JoyalSupport (R : Type u) (L : Type v) [CommSemiring R] [DistribLattice L]
    [BoundedOrder L] where
  /-- Underlying function of a Joyal support. -/
  toFun : R → L
  /-- A Joyal support sends `1` to `⊤`. -/
  map_one' : toFun 1 = ⊤
  /-- A Joyal support sends `0` to `⊥`. -/
  map_zero' : toFun 0 = ⊥
  /-- A Joyal support turns multiplication into binary meets. -/
  map_mul' : ∀ f g : R, toFun (f * g) = toFun f ⊓ toFun g
  /-- A Joyal support satisfies join subadditivity `d (f + g) ≤ d f ⊔ d g`. -/
  map_add_le' : ∀ f g : R, toFun (f + g) ≤ toFun f ⊔ toFun g

namespace JoyalSupport

section Semiring

variable {R : Type u} [CommSemiring R] {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- Function coercion for bundled Joyal supports. -/
instance instFunLike : FunLike (JoyalSupport R L) R L where
  coe := toFun
  coe_injective d₁ d₂ h := by cases d₁; cases d₂; congr

@[simp] theorem toFun_eq_coe (d : JoyalSupport R L) : d.toFun = d := rfl

@[simp, grind =] theorem mk_apply (f : R → L) (h1 : f 1 = ⊤) (h0 : f 0 = ⊥)
    (hm : ∀ a b, f (a * b) = f a ⊓ f b) (ha : ∀ a b, f (a + b) ≤ f a ⊔ f b) (r : R) :
    (mk f h1 h0 hm ha) r = f r := rfl

/-- Every bundled `JoyalSupport` satisfies `IsJoyalSupport`. -/
theorem isJoyalSupport (d : JoyalSupport R L) : IsJoyalSupport d :=
  ⟨⟨d.map_one', d.map_zero'⟩, d.map_mul', d.map_add_le'⟩

/-- Bundle a map satisfying `IsJoyalSupport` into a `JoyalSupport`. -/
def ofIsJoyalSupport (d : R → L) (hd : IsJoyalSupport d) : JoyalSupport R L :=
  ⟨d, hd.map_one, hd.map_zero, hd.map_mul, hd.map_add_le⟩

@[simp, grind =] theorem ofIsJoyalSupport_apply (d : R → L) (hd : IsJoyalSupport d) (r : R) :
    ofIsJoyalSupport d hd r = d r := rfl

@[simp, grind =] theorem map_one (d : JoyalSupport R L) : d 1 = ⊤ := d.map_one'

@[simp, grind =] theorem map_zero (d : JoyalSupport R L) : d 0 = ⊥ := d.map_zero'

@[simp, grind =] theorem map_mul (d : JoyalSupport R L) (f g : R) : d (f * g) = d f ⊓ d g :=
  d.map_mul' f g

theorem map_add_le (d : JoyalSupport R L) (f g : R) : d (f + g) ≤ d f ⊔ d g := d.map_add_le' f g

/-- Precompose a bundled Joyal support with a semiring homomorphism. -/
def compRingHom {S : Type w} [CommSemiring S] (d : JoyalSupport R L) (φ : S →+* R) :
    JoyalSupport S L :=
  ofIsJoyalSupport (d ∘ φ) (d.isJoyalSupport.comp_ringHom φ)

@[simp, grind =] theorem compRingHom_apply {S : Type w} [CommSemiring S] (d : JoyalSupport R L)
    (φ : S →+* R) (s : S) : d.compRingHom φ s = d (φ s) := rfl

/-- Postcompose a bundled Joyal support with a bounded lattice homomorphism. -/
def compBoundedLatticeHom {M : Type w} [DistribLattice M] [BoundedOrder M]
    (ψ : BoundedLatticeHom L M) (d : JoyalSupport R L) : JoyalSupport R M :=
  ofIsJoyalSupport (ψ ∘ d) (d.isJoyalSupport.comp_boundedLatticeHom ψ)

@[simp, grind =] theorem compBoundedLatticeHom_apply {M : Type w} [DistribLattice M]
    [BoundedOrder M] (ψ : BoundedLatticeHom L M) (d : JoyalSupport R L) (r : R) :
    d.compBoundedLatticeHom ψ r = ψ (d r) := rfl

end Semiring

@[simp, grind =] theorem map_neg {R : Type u} [CommRing R] {L : Type v} [DistribLattice L]
    [BoundedOrder L] (d : JoyalSupport R L) (f : R) : d (-f) = d f :=
  d.isJoyalSupport.map_neg f

end JoyalSupport

/-! ### 2. Español Construction of `ZariskiLattice R` -/

/-- Setoid on `List R` identifying generator lists whose generated ideals have equal radicals. -/
def zariskiListSetoid (R : Type u) [CommSemiring R] : Setoid (List R) where
  r l₁ l₂ := (Ideal.span {x : R | x ∈ l₁}).radical = (Ideal.span {x : R | x ∈ l₂}).radical
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- The *Zariski lattice* `ZariskiLattice R` of a commutative semiring `R`, constructed via
Español's small quotient of `List R` modulo equality of radical ideals. -/
def ZariskiLattice (R : Type u) [CommSemiring R] : Type u :=
  Quotient (zariskiListSetoid R)

namespace ZariskiLattice

section LatticeStructure

variable {R : Type u} [CommSemiring R]

/-- Element of `ZariskiLattice R` represented by a finite list of generators. -/
def ofList (l : List R) : ZariskiLattice R := Quotient.mk (zariskiListSetoid R) l

theorem ofList_surjective : Function.Surjective (ofList (R := R)) := Quotient.mk_surjective

/-- Basic Joyal generator `D(f)` of `ZariskiLattice R`, represented by `[f]`. -/
def basic (f : R) : ZariskiLattice R := ofList [f]

theorem basic_def (f : R) : basic f = ofList [f] := rfl

/-- Element of `ZariskiLattice R` represented by a `Fin n`-indexed family of generators. -/
def ofFin {n : ℕ} (f : Fin n → R) : ZariskiLattice R := ofList (List.ofFn f)

theorem ofFin_def {n : ℕ} (f : Fin n → R) : ofFin f = ofList (List.ofFn f) := rfl

theorem ofList_eq_ofList_iff_radical_eq {l₁ l₂ : List R} :
    ofList l₁ = ofList l₂ ↔
      (Ideal.span {x : R | x ∈ l₁}).radical = (Ideal.span {x : R | x ∈ l₂}).radical := Quotient.eq

private lemma radical_span_le_iff {s₁ s₂ : Set R} :
    (Ideal.span s₁).radical ≤ (Ideal.span s₂).radical ↔
      ∀ a ∈ s₁, ∃ k : ℕ, a ^ k ∈ Ideal.span s₂ :=
  ⟨fun h _ ha ↦ Ideal.mem_radical_iff.mp (h (Ideal.le_radical (Ideal.subset_span ha))), fun h ↦
    (Ideal.radical_mono (Ideal.span_le.mpr fun a ha ↦
      Ideal.mem_radical_iff.mpr (h a ha))).trans_eq (Ideal.radical_idem _)⟩

/-- Español's small elementwise criterion: two generator lists represent the same element of
`ZariskiLattice R` iff every entry of each list has a power in the ideal spanned by the other. -/
theorem ofList_eq_ofList_iff {l₁ l₂ : List R} :
    ofList l₁ = ofList l₂ ↔
      (∀ a ∈ l₁, ∃ k : ℕ, a ^ k ∈ Ideal.span {x : R | x ∈ l₂}) ∧
        (∀ b ∈ l₂, ∃ k : ℕ, b ^ k ∈ Ideal.span {x : R | x ∈ l₁}) := by
  rw [ofList_eq_ofList_iff_radical_eq, le_antisymm_iff, radical_span_le_iff, radical_span_le_iff]
  rfl

/-- Radical ideal canonically associated to an element of `ZariskiLattice R`. -/
def radicalIdeal : ZariskiLattice R → Ideal R :=
  Quotient.lift (fun l : List R ↦ (Ideal.span {x : R | x ∈ l}).radical) fun _ _ h ↦ h

theorem radicalIdeal_injective : Function.Injective (radicalIdeal (R := R)) :=
  Quotient.ind₂ fun _ _ h ↦ Quotient.sound h

theorem isRadical_radicalIdeal (u : ZariskiLattice R) : (radicalIdeal u).IsRadical :=
  Quotient.inductionOn u fun l ↦ Ideal.radical_isRadical (Ideal.span {x : R | x ∈ l})

@[simp, grind =] theorem radicalIdeal_ofList (l : List R) :
    radicalIdeal (ofList l) = (Ideal.span {x : R | x ∈ l}).radical := rfl

@[simp, grind =] theorem radicalIdeal_basic (f : R) :
    radicalIdeal (basic f) = (Ideal.span ({f} : Set R)).radical := by simp [basic_def]

@[simp, grind =] theorem radicalIdeal_ofFin {n : ℕ} (f : Fin n → R) :
    radicalIdeal (ofFin f) = (Ideal.span (Set.range f)).radical := by
  have hset : {x : R | x ∈ List.ofFn f} = Set.range f := by ext x; simp
  rw [ofFin_def, radicalIdeal_ofList, hset]

private lemma radical_sup_radical (I J : Ideal R) :
    (I.radical ⊔ J.radical).radical = (I ⊔ J).radical :=
  le_antisymm ((Ideal.radical_mono (sup_le (Ideal.radical_mono le_sup_left)
      (Ideal.radical_mono le_sup_right))).trans_eq (Ideal.radical_idem _))
    (Ideal.radical_mono (sup_le (Ideal.le_radical.trans le_sup_left)
      (Ideal.le_radical.trans le_sup_right)))

private lemma radical_span_append (l₁ l₂ : List R) :
    (Ideal.span {x : R | x ∈ l₁ ++ l₂}).radical =
      ((Ideal.span {x : R | x ∈ l₁}).radical ⊔
        (Ideal.span {x : R | x ∈ l₂}).radical).radical := by
  have hset : {x : R | x ∈ l₁ ++ l₂} = {x : R | x ∈ l₁} ∪ {x : R | x ∈ l₂} := by ext x; simp
  rw [hset, Ideal.span_union, radical_sup_radical]

/-- Pairwise product of two generator lists, representing binary meets in `ZariskiLattice R`. -/
protected def mulList (l₁ l₂ : List R) : List R := l₁.flatMap fun a ↦ l₂.map (a * ·)

private lemma radical_span_mulList (l₁ l₂ : List R) :
    (Ideal.span {x : R | x ∈ ZariskiLattice.mulList l₁ l₂}).radical =
      (Ideal.span {x : R | x ∈ l₁}).radical ⊓ (Ideal.span {x : R | x ∈ l₂}).radical := by
  set P := Ideal.span {x : R | x ∈ ZariskiLattice.mulList l₁ l₂}
  set I := Ideal.span {x : R | x ∈ l₁}; set J := Ideal.span {x : R | x ∈ l₂}
  refine le_antisymm (le_inf (Ideal.radical_mono (Ideal.span_le.mpr fun x hx ↦ ?_))
    (Ideal.radical_mono (Ideal.span_le.mpr fun x hx ↦ ?_))) ?_
  · rcases List.mem_flatMap.mp hx with ⟨a, ha, hmem⟩
    rcases List.mem_map.mp hmem with ⟨b, _, rfl⟩; exact I.mul_mem_right b (Ideal.subset_span ha)
  · rcases List.mem_flatMap.mp hx with ⟨a, _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩; exact J.mul_mem_left a (Ideal.subset_span hb)
  · have hmul_mem : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ P := fun x hx y hy ↦ by
      refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact P.add_mem h₁ h₂)
        (fun r _ _ h₀ ↦ by simpa [smul_eq_mul, mul_assoc] using P.mul_mem_left r h₀) hx
      refine Submodule.span_induction
        (fun b hb ↦ Ideal.subset_span
          (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩))
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact P.add_mem h₁ h₂)
        (fun r y₀ _ h₀ ↦ ?_) hy
      have heq : a * (r • y₀) = r * (a * y₀) := by simpa [smul_eq_mul] using mul_left_comm a r y₀
      rw [heq]; exact P.mul_mem_left r h₀
    rintro z ⟨hzI, hzJ⟩
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hzI; obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hzJ
    exact Ideal.mem_radical_iff.mpr ⟨m + n, by rw [pow_add]; exact hmul_mem _ hm _ hn⟩

/-- `ZariskiLattice R` is a distributive lattice ordered by inclusion of radical ideals. -/
instance instDistribLattice : DistribLattice (ZariskiLattice R) where
  le u v := radicalIdeal u ≤ radicalIdeal v
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := radicalIdeal_injective (le_antisymm h₁ h₂)
  sup := Quotient.map₂ (· ++ ·) fun l₁ l₁' h₁ l₂ l₂' h₂ ↦ by
    change (Ideal.span {x : R | x ∈ l₁ ++ l₂}).radical =
      (Ideal.span {x : R | x ∈ l₁' ++ l₂'}).radical
    rw [radical_span_append, radical_span_append, h₁, h₂]
  inf := Quotient.map₂ ZariskiLattice.mulList fun l₁ l₁' h₁ l₂ l₂' h₂ ↦ by
    change (Ideal.span {x : R | x ∈ ZariskiLattice.mulList l₁ l₂}).radical =
      (Ideal.span {x : R | x ∈ ZariskiLattice.mulList l₁' l₂'}).radical
    rw [radical_span_mulList, radical_span_mulList, h₁, h₂]
  le_sup_left u v := by
    rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
    change radicalIdeal (ofList l₁) ≤ (Ideal.span {x : R | x ∈ l₁ ++ l₂}).radical
    rw [radical_span_append]; exact le_sup_left.trans Ideal.le_radical
  le_sup_right u v := by
    rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
    change radicalIdeal (ofList l₂) ≤ (Ideal.span {x : R | x ∈ l₁ ++ l₂}).radical
    rw [radical_span_append]; exact le_sup_right.trans Ideal.le_radical
  sup_le u v w huv hvw := by
    rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
    change (Ideal.span {x : R | x ∈ l₁ ++ l₂}).radical ≤ radicalIdeal w
    rw [radical_span_append]
    exact (Ideal.radical_mono (sup_le huv hvw)).trans_eq (isRadical_radicalIdeal w).radical
  inf_le_left u v := by
    rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
    change (Ideal.span {x : R | x ∈ ZariskiLattice.mulList l₁ l₂}).radical ≤ _
    rw [radical_span_mulList]; exact inf_le_left
  inf_le_right u v := by
    rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
    change (Ideal.span {x : R | x ∈ ZariskiLattice.mulList l₁ l₂}).radical ≤ _
    rw [radical_span_mulList]; exact inf_le_right
  le_inf u v w huv huw := by
    rcases ofList_surjective v with ⟨l₁, rfl⟩; rcases ofList_surjective w with ⟨l₂, rfl⟩
    change _ ≤ (Ideal.span {x : R | x ∈ ZariskiLattice.mulList l₁ l₂}).radical
    rw [radical_span_mulList]; exact le_inf huv huw
  le_sup_inf u v w := by
    rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
    rcases ofList_surjective w with ⟨l₃, rfl⟩
    change (Ideal.span {x : R | x ∈ ZariskiLattice.mulList (l₁ ++ l₂) (l₁ ++ l₃)}).radical ≤
      (Ideal.span {x : R | x ∈ l₁ ++ ZariskiLattice.mulList l₂ l₃}).radical
    rw [radical_span_mulList, radical_span_append, radical_span_append, radical_span_append,
      radical_span_mulList]
    rintro a ⟨ha₁, ha₂⟩
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp ha₁; obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha₂
    obtain ⟨i₁, hi₁, j, hj, hmn₁⟩ := Submodule.mem_sup.mp hm
    obtain ⟨i₂, hi₂, k, hk, hmn₂⟩ := Submodule.mem_sup.mp hn
    refine Ideal.mem_radical_iff.mpr ⟨m + n, ?_⟩
    have hprod : a ^ (m + n) = (i₁ * (i₂ + k) + j * i₂) + j * k := by
      rw [pow_add, ← hmn₁, ← hmn₂]; ring
    rw [hprod]
    exact Submodule.add_mem_sup
      ((radicalIdeal (ofList l₁)).add_mem ((radicalIdeal (ofList l₁)).mul_mem_right _ hi₁)
        ((radicalIdeal (ofList l₁)).mul_mem_left _ hi₂))
      ⟨(radicalIdeal (ofList l₂)).mul_mem_right _ hj,
        (radicalIdeal (ofList l₃)).mul_mem_left _ hk⟩

theorem le_iff_radicalIdeal_le {u v : ZariskiLattice R} :
    u ≤ v ↔ radicalIdeal u ≤ radicalIdeal v := Iff.rfl

@[simp, grind =] theorem ofList_sup_ofList (l₁ l₂ : List R) :
    ofList l₁ ⊔ ofList l₂ = ofList (l₁ ++ l₂) := rfl

@[simp, grind =] theorem radicalIdeal_sup (u v : ZariskiLattice R) :
    radicalIdeal (u ⊔ v) = (radicalIdeal u ⊔ radicalIdeal v).radical := by
  rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
  exact radical_span_append l₁ l₂

@[simp, grind =] theorem radicalIdeal_inf (u v : ZariskiLattice R) :
    radicalIdeal (u ⊓ v) = radicalIdeal u ⊓ radicalIdeal v := by
  rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
  exact radical_span_mulList l₁ l₂

@[simp, grind =] theorem basic_mul (f g : R) : basic (f * g) = basic f ⊓ basic g := rfl

/-- `ZariskiLattice R` is a bounded lattice with `⊥ = ofList []` and `⊤ = ofList [1]`. -/
instance instBoundedOrder : BoundedOrder (ZariskiLattice R) where
  top := ofList [1]
  bot := ofList []
  le_top u := by
    rw [le_iff_radicalIdeal_le, ← basic_def, radicalIdeal_basic, Ideal.span_singleton_one,
      Ideal.radical_top]
    exact le_top
  bot_le u := by
    have hset : {x : R | x ∈ ([] : List R)} = ∅ := by ext x; simp
    rw [le_iff_radicalIdeal_le, radicalIdeal_ofList, hset, Ideal.span_empty]
    exact (Ideal.radical_mono bot_le).trans_eq (isRadical_radicalIdeal u).radical

/-- Default inhabitant `⊥` of `ZariskiLattice R`. -/
instance instInhabited : Inhabited (ZariskiLattice R) where default := ⊥

theorem bot_eq_ofList_nil : (⊥ : ZariskiLattice R) = ofList [] := rfl

theorem top_eq_ofList_one : (⊤ : ZariskiLattice R) = ofList [1] := rfl

@[simp, grind =] theorem basic_one : basic (1 : R) = ⊤ := rfl

@[simp, grind =] theorem radicalIdeal_bot :
    radicalIdeal (⊥ : ZariskiLattice R) = nilradical R := by
  have hset : {x : R | x ∈ ([] : List R)} = ∅ := by ext x; simp
  rw [bot_eq_ofList_nil, radicalIdeal_ofList, hset, Ideal.span_empty]; rfl

@[simp, grind =] theorem basic_zero : basic (0 : R) = ⊥ := by
  apply radicalIdeal_injective
  rw [radicalIdeal_basic, Ideal.span_singleton_eq_bot.mpr rfl, radicalIdeal_bot]; rfl

@[simp, grind =] theorem radicalIdeal_top : radicalIdeal (⊤ : ZariskiLattice R) = ⊤ := by
  rw [← basic_one, radicalIdeal_basic, Ideal.span_singleton_one, Ideal.radical_top]

/-- Every `ofList l` decomposes as the iterated binary join of basic supports of `l`. -/
theorem ofList_eq_foldr_basic (l : List R) :
    ofList l = l.foldr (fun x acc ↦ basic x ⊔ acc) ⊥ := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    change ofList ([a] ++ tl) = basic a ⊔ tl.foldr (fun x acc ↦ basic x ⊔ acc) ⊥
    rw [← ofList_sup_ofList, ← basic_def, ih]

/-- Every `ofFin f` equals the finitary supremum of `basic (f i)` over `Fin n`. -/
theorem ofFin_eq_finset_sup_basic {n : ℕ} (f : Fin n → R) :
    ofFin f = Finset.univ.sup (fun i ↦ basic (f i)) := by
  apply le_antisymm
  · rw [le_iff_radicalIdeal_le, radicalIdeal_ofFin]
    refine (Ideal.radical_mono (Ideal.span_le.mpr ?_)).trans_eq (isRadical_radicalIdeal _).radical
    rintro _ ⟨i, rfl⟩
    have hi : basic (f i) ≤ Finset.univ.sup (fun j ↦ basic (f j)) :=
      Finset.le_sup (f := fun j ↦ basic (f j)) (Finset.mem_univ i)
    rw [le_iff_radicalIdeal_le, radicalIdeal_basic] at hi
    exact hi (Ideal.le_radical (Ideal.subset_span rfl))
  · refine Finset.sup_le fun i _ ↦ ?_
    rw [le_iff_radicalIdeal_le, radicalIdeal_basic, radicalIdeal_ofFin]
    exact Ideal.radical_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span ⟨i, rfl⟩)))

/-- Every element of `ZariskiLattice R` is a finite join of basic supports. -/
theorem exists_fin_sup_basic (u : ZariskiLattice R) :
    ∃ (n : ℕ) (f : Fin n → R), u = Finset.univ.sup (fun i ↦ basic (f i)) := by
  obtain ⟨l, rfl⟩ := ofList_surjective u
  exact ⟨l.length, l.get, by rw [← ofFin_eq_finset_sup_basic, ofFin_def, List.ofFn_get]⟩

/-- `ZariskiLattice R` is a subsingleton if and only if `R` is a subsingleton. -/
theorem subsingleton_iff : Subsingleton (ZariskiLattice R) ↔ Subsingleton R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨fun _ _ ↦ radicalIdeal_injective (Subsingleton.elim _ _)⟩⟩
  have htop : radicalIdeal (⊤ : ZariskiLattice R) = radicalIdeal (⊥ : ZariskiLattice R) :=
    congrArg radicalIdeal (Subsingleton.elim ⊤ ⊥)
  rw [radicalIdeal_top, radicalIdeal_bot] at htop
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ nilradical R)
  rw [one_pow] at hk; exact subsingleton_of_zero_eq_one hk.symm

/-- `ZariskiLattice R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (ZariskiLattice R) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_subsingleton_iff_nontrivial]
  infer_instance

/-- The canonical map `basic : R → ZariskiLattice R` is a Joyal support. -/
theorem isJoyalSupport_basic : IsJoyalSupport (basic (R := R)) := by
  refine ⟨⟨basic_one, basic_zero⟩, basic_mul, fun f g ↦ ?_⟩
  rw [le_iff_radicalIdeal_le, radicalIdeal_basic, basic_def, basic_def, ofList_sup_ofList,
    radicalIdeal_ofList]
  refine Ideal.radical_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  exact (Ideal.span {x : R | x ∈ ([f, g] : List R)}).add_mem
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

end LatticeStructure

/-! ### 3. Universal Property & Functoriality -/

/-- Universal bundled Joyal support `R → ZariskiLattice R`. -/
def basicSupport (R : Type u) [CommSemiring R] : JoyalSupport R (ZariskiLattice R) :=
  JoyalSupport.ofIsJoyalSupport basic isJoyalSupport_basic

theorem basicSupport_def (R : Type u) [CommSemiring R] :
    basicSupport R = JoyalSupport.ofIsJoyalSupport basic isJoyalSupport_basic := rfl

section UniversalAndFunctorial

variable {R : Type u} [CommSemiring R] {L : Type v} [DistribLattice L] [BoundedOrder L]

@[simp, grind =] theorem basicSupport_apply (f : R) : basicSupport R f = basic f := rfl

/-- Fold evaluation of a Joyal support along a generator list. -/
protected def evalList (d : JoyalSupport R L) (l : List R) : L :=
  l.foldr (fun x acc ↦ d x ⊔ acc) ⊥

/-- Monotonicity of list-fold evaluation of a Joyal support under radical inclusion. -/
protected theorem evalList_le_of_radical_le (d : JoyalSupport R L) {l₁ l₂ : List R}
    (h : (Ideal.span {x : R | x ∈ l₁}).radical ≤ (Ideal.span {x : R | x ∈ l₂}).radical) :
    ZariskiLattice.evalList d l₁ ≤ ZariskiLattice.evalList d l₂ := by
  have hall : ∀ a ∈ l₁, d a ≤ ZariskiLattice.evalList d l₂ := fun a ha ↦
    d.isJoyalSupport.le_foldr_of_mem_radical_span l₂ (h (Ideal.le_radical (Ideal.subset_span ha)))
  suffices ∀ m : List R, (∀ a ∈ m, d a ≤ ZariskiLattice.evalList d l₂) →
      ZariskiLattice.evalList d m ≤ ZariskiLattice.evalList d l₂ from this l₁ hall
  intro m hm; induction m with
  | nil => exact bot_le
  | cons a tl ih =>
    exact sup_le (hm a List.mem_cons_self) (ih fun b hb ↦ hm b (List.mem_cons_of_mem a hb))

private lemma evalList_append (d : JoyalSupport R L) (l₁ l₂ : List R) :
    ZariskiLattice.evalList d (l₁ ++ l₂) =
      ZariskiLattice.evalList d l₁ ⊔ ZariskiLattice.evalList d l₂ := by
  induction l₁ with
  | nil => simp [ZariskiLattice.evalList]
  | cons a tl ih =>
    change d a ⊔ ZariskiLattice.evalList d (tl ++ l₂) =
      (d a ⊔ ZariskiLattice.evalList d tl) ⊔ ZariskiLattice.evalList d l₂
    rw [ih, sup_assoc]

private lemma evalList_map_mul (d : JoyalSupport R L) (a : R) (l₂ : List R) :
    ZariskiLattice.evalList d (l₂.map (a * ·)) = d a ⊓ ZariskiLattice.evalList d l₂ := by
  induction l₂ with
  | nil => simp [ZariskiLattice.evalList]
  | cons b tl ih =>
    change d (a * b) ⊔ ZariskiLattice.evalList d (tl.map (a * ·)) =
      d a ⊓ (d b ⊔ ZariskiLattice.evalList d tl)
    rw [d.map_mul, ih, inf_sup_left]

private lemma evalList_mulList (d : JoyalSupport R L) (l₁ l₂ : List R) :
    ZariskiLattice.evalList d (ZariskiLattice.mulList l₁ l₂) =
      ZariskiLattice.evalList d l₁ ⊓ ZariskiLattice.evalList d l₂ := by
  induction l₁ with
  | nil => simp [ZariskiLattice.mulList, ZariskiLattice.evalList]
  | cons a tl ih =>
    change ZariskiLattice.evalList d (l₂.map (a * ·) ++ ZariskiLattice.mulList tl l₂) =
      (d a ⊔ ZariskiLattice.evalList d tl) ⊓ ZariskiLattice.evalList d l₂
    rw [evalList_append, evalList_map_mul, ih, inf_sup_right]

/-- Universal property of `ZariskiLattice R`: any Joyal support lifts to a `BoundedLatticeHom`. -/
def lift (d : JoyalSupport R L) : BoundedLatticeHom (ZariskiLattice R) L where
  toFun := Quotient.lift (ZariskiLattice.evalList d) fun _ _ h ↦
    le_antisymm (ZariskiLattice.evalList_le_of_radical_le d h.le)
      (ZariskiLattice.evalList_le_of_radical_le d h.ge)
  map_sup' u v := by
    rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
    exact evalList_append d l₁ l₂
  map_inf' u v := by
    rcases ofList_surjective u with ⟨l₁, rfl⟩; rcases ofList_surjective v with ⟨l₂, rfl⟩
    exact evalList_mulList d l₁ l₂
  map_top' := by simp [top_eq_ofList_one, ofList, ZariskiLattice.evalList]
  map_bot' := rfl

@[simp, grind =] theorem lift_ofList (d : JoyalSupport R L) (l : List R) :
    lift d (ofList l) = l.foldr (fun x acc ↦ d x ⊔ acc) ⊥ := rfl

@[simp, grind =] theorem lift_basic (d : JoyalSupport R L) (f : R) : lift d (basic f) = d f := by
  simp [basic_def]

@[simp, grind =] theorem lift_ofFin (d : JoyalSupport R L) {n : ℕ} (f : Fin n → R) :
    lift d (ofFin f) = Finset.univ.sup (fun i ↦ d (f i)) := by
  rw [ofFin_eq_finset_sup_basic, map_finset_sup]; congr 1; ext i; exact lift_basic d (f i)

/-- Bounded lattice homomorphisms out of `ZariskiLattice R` are uniquely determined on `basic`. -/
theorem hom_ext {φ ψ : BoundedLatticeHom (ZariskiLattice R) L}
    (h : ∀ f : R, φ (basic f) = ψ (basic f)) : φ = ψ := by
  ext u; obtain ⟨l, rfl⟩ := ofList_surjective u; rw [ofList_eq_foldr_basic]
  induction l with
  | nil => simp
  | cons a tl ih => simp [map_sup, h a, ih]

/-- Universal equivalence between Joyal supports and bounded lattice homomorphisms. -/
def liftEquiv : JoyalSupport R L ≃ BoundedLatticeHom (ZariskiLattice R) L where
  toFun := lift
  invFun φ := (basicSupport R).compBoundedLatticeHom φ
  left_inv d := by ext f; simp
  right_inv φ := hom_ext fun f ↦ by simp

@[simp, grind =] theorem liftEquiv_apply (d : JoyalSupport R L) : liftEquiv d = lift d := rfl

@[simp, grind =] theorem liftEquiv_symm_apply (φ : BoundedLatticeHom (ZariskiLattice R) L)
    (f : R) : liftEquiv.symm φ f = φ (basic f) := rfl

/-- Unbundled existence and uniqueness of the bounded lattice homomorphism extending `d`. -/
theorem existsUnique_boundedLatticeHom_of_isJoyalSupport {d : R → L} (hd : IsJoyalSupport d) :
    ∃! φ : BoundedLatticeHom (ZariskiLattice R) L, ∀ f : R, φ (basic f) = d f :=
  ⟨lift (JoyalSupport.ofIsJoyalSupport d hd), fun f ↦ by simp,
    fun _ hψ ↦ hom_ext fun f ↦ by simp [hψ f]⟩

/-- Covariant functoriality of `ZariskiLattice` along a semiring homomorphism. -/
def map {S : Type v} [CommSemiring S] (φ : R →+* S) :
    BoundedLatticeHom (ZariskiLattice R) (ZariskiLattice S) :=
  lift ((basicSupport S).compRingHom φ)

@[simp, grind =] theorem map_basic {S : Type v} [CommSemiring S] (φ : R →+* S) (f : R) :
    map φ (basic f) = basic (φ f) := by simp [map]

@[simp, grind =] theorem map_ofList {S : Type v} [CommSemiring S] (φ : R →+* S) (l : List R) :
    map φ (ofList l) = ofList (l.map φ) := by
  rw [ofList_eq_foldr_basic, ofList_eq_foldr_basic]
  induction l with
  | nil => simp
  | cons a tl ih => simp [map_sup, ih]

@[simp, grind =] theorem map_ofFin {S : Type v} [CommSemiring S] (φ : R →+* S) {n : ℕ}
    (f : Fin n → R) : map φ (ofFin f) = ofFin (φ ∘ f) := by
  rw [ofFin_def, map_ofList, List.map_ofFn, ofFin_def]

@[simp] theorem map_id : map (RingHom.id R) = BoundedLatticeHom.id (ZariskiLattice R) :=
  hom_ext fun f ↦ by simp

theorem map_comp {S : Type v} {T : Type w} [CommSemiring S] [CommSemiring T] (ψ : S →+* T)
    (φ : R →+* S) : map (ψ.comp φ) = (map ψ).comp (map φ) := hom_ext fun f ↦ by simp

@[simp] theorem map_comp_apply {S : Type v} {T : Type w} [CommSemiring S] [CommSemiring T]
    (ψ : S →+* T) (φ : R →+* S) (u : ZariskiLattice R) : map ψ (map φ u) = map (ψ.comp φ) u := by
  rw [map_comp]; rfl

/-- A semiring isomorphism induces an order isomorphism on Zariski lattices. -/
def congrRingEquiv {S : Type v} [CommSemiring S] (e : R ≃+* S) :
    ZariskiLattice R ≃o ZariskiLattice S where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv u := by simp
  right_inv v := by simp
  map_rel_iff' := ⟨fun h ↦ by simpa using OrderHomClass.mono (map e.symm.toRingHom) h,
    fun h ↦ OrderHomClass.mono (map e.toRingHom) h⟩

@[simp, grind =] theorem congrRingEquiv_apply {S : Type v} [CommSemiring S] (e : R ≃+* S)
    (u : ZariskiLattice R) : congrRingEquiv e u = map e.toRingHom u := rfl

@[simp, grind =] theorem congrRingEquiv_symm {S : Type v} [CommSemiring S] (e : R ≃+* S) :
    (congrRingEquiv e).symm = congrRingEquiv e.symm := rfl

end UniversalAndFunctorial

/-! ### 4. Radical, Unit, Cover & Localization Downset Isomorphism -/

section LocalizationAndCovers

variable {R : Type u} [CommSemiring R]

theorem basic_le_basic_iff (g f : R) :
    basic g ≤ basic f ↔
      (Ideal.span ({g} : Set R)).radical ≤ (Ideal.span ({f} : Set R)).radical := by
  simp [le_iff_radicalIdeal_le]

/-- `basic g ≤ basic f` holds if and only if `g` belongs to the radical of `(f)`. -/
theorem basic_le_basic_iff_mem_radical (g f : R) :
    basic g ≤ basic f ↔ g ∈ (Ideal.span ({f} : Set R)).radical := by
  rw [basic_le_basic_iff]
  refine ⟨fun h ↦ h (Ideal.le_radical (Ideal.subset_span rfl)), fun hg ↦ ?_⟩
  exact (Ideal.radical_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))).trans_eq
    (Ideal.radical_idem _)

/-- `basic g ≤ basic f` holds iff `f` becomes a unit in any localization away from `g`. -/
theorem basic_le_basic_iff_isUnit_algebraMap (g f : R) {S : Type v} [CommSemiring S] [Algebra R S]
    [IsLocalization.Away g S] : basic g ≤ basic f ↔ IsUnit (algebraMap R S f) := by
  rw [basic_le_basic_iff_mem_radical, Ideal.mem_radical_iff,
    IsLocalization.Away.algebraMap_isUnit_iff g]
  simp [Ideal.mem_span_singleton]

/-- A basic support equals `⊤` if and only if its defining element is a unit. -/
theorem basic_eq_top_iff (f : R) : basic f = ⊤ ↔ IsUnit f := by
  refine ⟨fun hf ↦ ?_, isJoyalSupport_basic.eq_top_of_isUnit⟩
  have hle : basic 1 ≤ basic f := by rw [basic_one, hf]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((basic_le_basic_iff_mem_radical 1 f).mp hle)
  rw [one_pow, Ideal.mem_span_singleton] at hn; exact isUnit_of_dvd_one hn

/-- `ofList l = ⊤` holds if and only if `1` lies in the ideal generated by the entries of `l`. -/
theorem ofList_eq_top_iff (l : List R) :
    ofList l = ⊤ ↔ (1 : R) ∈ Ideal.span {x : R | x ∈ l} := by
  refine ⟨fun hl ↦ ?_, fun h1 ↦ radicalIdeal_injective ?_⟩
  · have hrad : (1 : R) ∈ (Ideal.span {x : R | x ∈ l}).radical := by
      rw [← radicalIdeal_ofList, hl, radicalIdeal_top]; exact Submodule.mem_top
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad; simpa using hn
  · rw [radicalIdeal_ofList, (Ideal.eq_top_iff_one _).mpr h1, Ideal.radical_top, radicalIdeal_top]

private lemma radicalIdeal_finset_sup {ι : Type*} (s : Finset ι) (f : ι → R) :
    radicalIdeal (s.sup (fun i ↦ basic (f i))) = (Ideal.span (f '' (s : Set ι))).radical := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radicalIdeal_bot]; rfl
  | insert a s _ ih =>
    have hset : f '' ((insert a s : Finset ι) : Set ι) = {f a} ∪ f '' (s : Set ι) := by
      ext x; simp
    rw [Finset.sup_insert, radicalIdeal_sup, radicalIdeal_basic, ih, radical_sup_radical,
      ← Ideal.span_union, hset]

/-- A finite family of basic supports covers `⊤` iff the elements generate the unit ideal. -/
theorem finset_sup_basic_eq_top_iff {ι : Type*} (s : Finset ι) (f : ι → R) :
    s.sup (fun i ↦ basic (f i)) = ⊤ ↔ (1 : R) ∈ Ideal.span (f '' (s : Set ι)) := by
  refine ⟨fun htop ↦ ?_, fun h1 ↦ radicalIdeal_injective ?_⟩
  · have hrad : (1 : R) ∈ (Ideal.span (f '' (s : Set ι))).radical := by
      rw [← radicalIdeal_finset_sup, htop, radicalIdeal_top]; exact Submodule.mem_top
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad; simpa using hn
  · rw [radicalIdeal_finset_sup, (Ideal.eq_top_iff_one _).mpr h1, Ideal.radical_top,
      radicalIdeal_top]

/-- `Fin n`-indexed basic cover characterization by unimodularity. -/
theorem univ_sup_basic_eq_top_iff {n : ℕ} (f : Fin n → R) :
    Finset.univ.sup (fun i ↦ basic (f i)) = ⊤ ↔ (1 : R) ∈ Ideal.span (Set.range f) := by
  simpa using finset_sup_basic_eq_top_iff (Finset.univ : Finset (Fin n)) f

/-- Absorbing powers of `f` inside `basic · ⊓ basic f`. -/
theorem basic_mul_pow_inf_basic (a f : R) (t : ℕ) :
    basic (a * f ^ t) ⊓ basic f = basic a ⊓ basic f := by
  cases t with
  | zero => simp
  | succ k => rw [basic_mul, isJoyalSupport_basic.map_pow_succ, inf_assoc, inf_idem]

/-- Canonical Joyal support `Localization.Away f → Set.Iic (basic f)` sending `a / f^n` to
`basic a ⊓ basic f`. -/
def awaySupport (f : R) : JoyalSupport (Localization.Away f) (Set.Iic (basic f)) where
  toFun x :=
    Localization.liftOn x (fun a _ ↦ ⟨basic a ⊓ basic f, Set.mem_Iic.mpr inf_le_right⟩)
      fun {a c b d} h ↦ Subtype.ext <| by
        dsimp only
        obtain ⟨e, he⟩ := Localization.r_iff_exists.mp h
        obtain ⟨k, hk⟩ := b.2; obtain ⟨m, hm⟩ := d.2; obtain ⟨t, ht⟩ := e.2
        have hmul : a * f ^ (m + t) = c * f ^ (k + t) := by
          calc
            a * f ^ (m + t) = (e : R) * ((d : R) * a) := by rw [← ht, ← hm]; ring
            _ = (e : R) * ((b : R) * c) := he
            _ = c * f ^ (k + t) := by rw [← ht, ← hk]; ring
        rw [← basic_mul_pow_inf_basic a f (m + t), hmul, basic_mul_pow_inf_basic]
  map_one' := Subtype.ext <| by
    rw [← Localization.mk_one]; change basic 1 ⊓ basic f = basic f; simp
  map_zero' := Subtype.ext <| by
    rw [← Localization.mk_zero (1 : Submonoid.powers f)]; change basic 0 ⊓ basic f = ⊥; simp
  map_mul' x y :=
    Localization.induction_on₂ x y fun ⟨a, _⟩ ⟨c, _⟩ ↦ Subtype.ext <| by
      change basic (a * c) ⊓ basic f = (basic a ⊓ basic f) ⊓ (basic c ⊓ basic f)
      rw [basic_mul, inf_inf_distrib_right]
  map_add_le' x y :=
    Localization.induction_on₂ x y fun ⟨a, b⟩ ⟨c, d⟩ ↦ by
      rw [Localization.add_mk]
      change basic ((b : R) * c + (d : R) * a) ⊓ basic f ≤
        (basic a ⊓ basic f) ⊔ (basic c ⊓ basic f)
      obtain ⟨k, hk⟩ := b.2; obtain ⟨m, hm⟩ := d.2
      calc
        basic ((b : R) * c + (d : R) * a) ⊓ basic f
            ≤ (basic ((b : R) * c) ⊔ basic ((d : R) * a)) ⊓ basic f :=
              inf_le_inf_right _ (isJoyalSupport_basic.map_add_le _ _)
        _ = (basic (c * f ^ k) ⊓ basic f) ⊔ (basic (a * f ^ m) ⊓ basic f) := by
              rw [← hk, ← hm, mul_comm (f ^ k) c, mul_comm (f ^ m) a, inf_sup_right]
        _ = (basic a ⊓ basic f) ⊔ (basic c ⊓ basic f) := by
              rw [basic_mul_pow_inf_basic, basic_mul_pow_inf_basic, sup_comm]

@[simp, grind =] theorem coe_awaySupport_mk (f a : R) (b : Submonoid.powers f) :
    (awaySupport f (Localization.mk a b) : ZariskiLattice R) = basic a ⊓ basic f := rfl

@[simp, grind =] theorem coe_awaySupport_mk' (f a : R) (b : Submonoid.powers f) :
    (awaySupport f (IsLocalization.mk' (Localization.Away f) a b) : ZariskiLattice R) =
      basic a ⊓ basic f := by rw [← Localization.mk_eq_mk'_apply, coe_awaySupport_mk]

@[simp, grind =] theorem coe_awaySupport_algebraMap (f a : R) :
    (awaySupport f (algebraMap R (Localization.Away f) a) : ZariskiLattice R) =
      basic a ⊓ basic f := by rw [← Localization.mk_one_eq_algebraMap, coe_awaySupport_mk]

/-- Canonical bounded lattice homomorphism from `ZariskiLattice (Localization.Away f)` to
`Set.Iic (basic f)`. -/
def awayToIic (f : R) :
    BoundedLatticeHom (ZariskiLattice (Localization.Away f)) (Set.Iic (basic f)) :=
  lift (awaySupport f)

@[simp, grind =] theorem awayToIic_basic (f : R) (z : Localization.Away f) :
    awayToIic f (basic z) = awaySupport f z := lift_basic (awaySupport f) z

/-- Factorization of `u ↦ u ⊓ basic f` through `map (algebraMap R (Localization.Away f))`. -/
@[simp, grind =] theorem coe_awayToIic_map_algebraMap (f : R) (u : ZariskiLattice R) :
    (awayToIic f (map (algebraMap R (Localization.Away f)) u) : ZariskiLattice R) =
      u ⊓ basic f := by
  let infHom : BoundedLatticeHom (ZariskiLattice R) (Set.Iic (basic f)) :=
    { toFun := fun v ↦ ⟨v ⊓ basic f, Set.mem_Iic.mpr inf_le_right⟩
      map_sup' := fun _ _ ↦ Subtype.ext (by simp [inf_sup_right])
      map_inf' := fun _ _ ↦ Subtype.ext (by simp [inf_inf_distrib_right])
      map_top' := Subtype.ext (by simp)
      map_bot' := Subtype.ext (by simp) }
  have heq : (awayToIic f).comp (map (algebraMap R (Localization.Away f))) = infHom :=
    hom_ext fun a ↦ Subtype.ext (by simp [infHom])
  exact congrArg Subtype.val (DFunLike.congr_fun heq u)

/-- Bounded lattice homomorphism `Set.Iic (basic f) → ZariskiLattice (Localization.Away f)`. -/
protected def iicToAway (f : R) :
    BoundedLatticeHom (Set.Iic (basic f)) (ZariskiLattice (Localization.Away f)) where
  toFun v := map (algebraMap R (Localization.Away f)) v.1
  map_sup' v₁ v₂ := map_sup (map (algebraMap R (Localization.Away f))) v₁.1 v₂.1
  map_inf' v₁ v₂ := map_inf (map (algebraMap R (Localization.Away f))) v₁.1 v₂.1
  map_top' := by
    change map (algebraMap R (Localization.Away f)) (basic f) = ⊤
    rw [map_basic, basic_eq_top_iff]; exact IsLocalization.Away.algebraMap_isUnit f
  map_bot' := map_bot (map (algebraMap R (Localization.Away f)))

/-- Left-inverse identity `(iicToAway f) ∘ (awayToIic f) = id`. -/
protected theorem iicToAway_awayToIic (f : R) (w : ZariskiLattice (Localization.Away f)) :
    ZariskiLattice.iicToAway f (awayToIic f w) = w := by
  have hcomp : (ZariskiLattice.iicToAway f).comp (awayToIic f) =
      BoundedLatticeHom.id (ZariskiLattice (Localization.Away f)) := by
    refine hom_ext fun z ↦ Localization.induction_on z fun ⟨a, b⟩ ↦ ?_
    obtain ⟨n, hn⟩ := b.2; dsimp only at hn
    simp only [BoundedLatticeHom.comp_apply, awayToIic_basic, ZariskiLattice.iicToAway,
      BoundedLatticeHom.coe_mk, LatticeHom.coe_mk, SupHom.coe_mk, coe_awaySupport_mk, map_inf,
      map_basic, BoundedLatticeHom.id_apply]
    have hf_unit : IsUnit (algebraMap R (Localization.Away f) f) :=
      IsLocalization.Away.algebraMap_isUnit f
    have hfn_unit : IsUnit (algebraMap R (Localization.Away f) (f ^ n)) := by
      rw [map_pow]; exact hf_unit.pow n
    have hmul : Localization.mk a b * algebraMap R (Localization.Away f) (f ^ n) =
        algebraMap R (Localization.Away f) a := by
      rw [Localization.mk_eq_mk'_apply, hn]
      exact IsLocalization.mk'_spec (Localization.Away f) a b
    rw [(basic_eq_top_iff _).mpr hf_unit, inf_top_eq, ← hmul, basic_mul,
      (basic_eq_top_iff _).mpr hfn_unit, inf_top_eq]
  exact DFunLike.congr_fun hcomp w

/-- The Zariski lattice of `Localization.Away f` is canonically order-isomorphic to the principal
downset `Set.Iic (basic f)` in `ZariskiLattice R`. -/
def awayOrderIsoIic (f : R) : ZariskiLattice (Localization.Away f) ≃o Set.Iic (basic f) where
  toFun := awayToIic f
  invFun := ZariskiLattice.iicToAway f
  left_inv := ZariskiLattice.iicToAway_awayToIic f
  right_inv v := Subtype.ext <| by
    change (awayToIic f (map (algebraMap R (Localization.Away f)) v.1) : ZariskiLattice R) = v.1
    rw [coe_awayToIic_map_algebraMap]; exact inf_of_le_left (Set.mem_Iic.mp v.2)
  map_rel_iff' := ⟨fun h ↦ by
      simpa [ZariskiLattice.iicToAway_awayToIic] using
        OrderHomClass.mono (ZariskiLattice.iicToAway f) h,
    fun h ↦ OrderHomClass.mono (awayToIic f) h⟩

@[simp, grind =] theorem awayOrderIsoIic_apply (f : R)
    (w : ZariskiLattice (Localization.Away f)) : awayOrderIsoIic f w = awayToIic f w := rfl

@[simp, grind =] theorem awayOrderIsoIic_symm_apply (f : R) (v : Set.Iic (basic f)) :
    (awayOrderIsoIic f).symm v = map (algebraMap R (Localization.Away f)) v.1 := rfl

end LocalizationAndCovers

end ZariskiLattice

end Ring

/-! ### 5. Classical Spectral Space Comparison & Arithmetic Witnesses -/

namespace PrimeSpectrum

section CompactOpens

variable {R : Type u} [CommSemiring R] {S : Type v} [CommSemiring S]

/-- Pullback of compact open subsets along `PrimeSpectrum.comap φ`. -/
def comapCompactOpens (φ : R →+* S) (K : TopologicalSpace.CompactOpens (PrimeSpectrum R)) :
    TopologicalSpace.CompactOpens (PrimeSpectrum S) where
  carrier := PrimeSpectrum.comap φ ⁻¹' K
  isCompact' := by
    exact (PrimeSpectrum.isSpectralMap_comap φ).isCompact_preimage_of_isOpen K.isOpen K.isCompact
  isOpen' := K.isOpen.preimage (PrimeSpectrum.continuous_comap φ)

@[simp, grind =] theorem coe_comapCompactOpens (φ : R →+* S)
    (K : TopologicalSpace.CompactOpens (PrimeSpectrum R)) :
    (comapCompactOpens φ K : Set (PrimeSpectrum S)) = PrimeSpectrum.comap φ ⁻¹' K := rfl

end CompactOpens

end PrimeSpectrum

namespace Ring.ZariskiLattice

/-- Joyal support sending `f : R` to the underlying set of `PrimeSpectrum.basicOpen f`. -/
protected def basicOpenSetSupport (R : Type u) [CommSemiring R] :
    JoyalSupport R (Set (PrimeSpectrum R)) where
  toFun f := PrimeSpectrum.basicOpen f
  map_one' := by simp
  map_zero' := by simp
  map_mul' f g := by ext p; simp [PrimeSpectrum.basicOpen_mul]
  map_add_le' f g p hp := by
    simp only [PrimeSpectrum.mem_basicOpen, SetLike.mem_coe, Set.mem_union] at hp ⊢
    by_contra h; push Not at h; exact hp (p.asIdeal.add_mem h.1 h.2)

section SpectralHelpers

variable {R : Type u} [CommSemiring R]

/-- Compactness and openness of lifted basic-open set supports. -/
protected theorem isCompact_and_isOpen_lift_basicOpenSetSupport (u : ZariskiLattice R) :
    IsCompact (lift (ZariskiLattice.basicOpenSetSupport R) u) ∧
      IsOpen (lift (ZariskiLattice.basicOpenSetSupport R) u) := by
  obtain ⟨l, rfl⟩ := ofList_surjective u; rw [lift_ofList]
  induction l with
  | nil => exact ⟨isCompact_empty, isOpen_empty⟩
  | cons a _ ih =>
    exact ⟨(PrimeSpectrum.isCompact_basicOpen a).union ih.1,
      PrimeSpectrum.isOpen_basicOpen.union ih.2⟩

private lemma lift_basicOpenSetSupport_eq_zeroLocus_compl (u : ZariskiLattice R) :
    lift (ZariskiLattice.basicOpenSetSupport R) u =
      (PrimeSpectrum.zeroLocus (radicalIdeal u))ᶜ := by
  obtain ⟨l, rfl⟩ := ofList_surjective u
  have hmem : ∀ p : PrimeSpectrum R, p ∈ lift (ZariskiLattice.basicOpenSetSupport R) (ofList l) ↔
      ∃ x ∈ l, x ∉ p.asIdeal := fun p ↦ by
    rw [lift_ofList]; induction l with
    | nil => simp
    | cons a _ ih =>
      simp only [List.foldr_cons, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]; rfl
  ext p; rw [hmem p, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, radicalIdeal_ofList]
  have hrad : ((Ideal.span {x : R | x ∈ l}).radical : Set R) ⊆ p.asIdeal ↔
      ∀ x ∈ l, x ∈ p.asIdeal := by
    rw [SetLike.coe_subset_coe]
    refine ⟨fun h x hx ↦ h (Ideal.le_radical (Ideal.subset_span hx)), fun h ↦ ?_⟩
    exact (Ideal.radical_mono (Ideal.span_le.mpr fun x hx ↦ h x hx)).trans_eq
      p.isPrime.isRadical.radical
  rw [hrad]; push Not; rfl

end SpectralHelpers

/-- Canonical map sending `u : ZariskiLattice R` to the corresponding compact open of
`PrimeSpectrum R`. -/
def toCompactOpens (R : Type u) [CommSemiring R] (u : ZariskiLattice R) :
    TopologicalSpace.CompactOpens (PrimeSpectrum R) :=
  ⟨⟨lift (ZariskiLattice.basicOpenSetSupport R) u,
      (ZariskiLattice.isCompact_and_isOpen_lift_basicOpenSetSupport u).1⟩,
    (ZariskiLattice.isCompact_and_isOpen_lift_basicOpenSetSupport u).2⟩

section SpectralProperties

variable {R : Type u} [CommSemiring R]

@[simp, grind =] theorem coe_toCompactOpens (u : ZariskiLattice R) :
    (toCompactOpens R u : Set (PrimeSpectrum R)) = (PrimeSpectrum.zeroLocus (radicalIdeal u))ᶜ :=
  lift_basicOpenSetSupport_eq_zeroLocus_compl u

@[simp, grind =] theorem toCompactOpens_basic (f : R) :
    toCompactOpens R (basic f) =
      ⟨⟨PrimeSpectrum.basicOpen f, PrimeSpectrum.isCompact_basicOpen f⟩,
        (PrimeSpectrum.basicOpen f).isOpen⟩ :=
  TopologicalSpace.CompactOpens.ext (lift_basic (ZariskiLattice.basicOpenSetSupport R) f)

theorem toCompactOpens_le_iff {u v : ZariskiLattice R} :
    toCompactOpens R u ≤ toCompactOpens R v ↔ u ≤ v := by
  rw [← SetLike.coe_subset_coe, coe_toCompactOpens, coe_toCompactOpens, Set.compl_subset_compl,
    PrimeSpectrum.zeroLocus_subset_zeroLocus_iff, (isRadical_radicalIdeal v).radical,
    le_iff_radicalIdeal_le]

/-- The canonical map `toCompactOpens R : ZariskiLattice R → CompactOpens (PrimeSpectrum R)` is
bijective. -/
theorem toCompactOpens_bijective : Function.Bijective (toCompactOpens R) := by
  refine ⟨fun u v h ↦ le_antisymm (toCompactOpens_le_iff.mp h.le)
    (toCompactOpens_le_iff.mp h.ge), fun K ↦ ?_⟩
  obtain ⟨B, hB, hK⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.open_eq_sUnion K.isOpen
  choose g hg using fun b : B ↦ hB b.2
  have hcov : (K : Set (PrimeSpectrum R)) ⊆
      ⋃ b : B, (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum R)) := by
    rw [hK]; intro p hp; rcases Set.mem_sUnion.mp hp with ⟨s, hsB, hps⟩
    have hgs : (PrimeSpectrum.basicOpen (g ⟨s, hsB⟩) : Set (PrimeSpectrum R)) = s := hg ⟨s, hsB⟩
    exact Set.mem_iUnion.mpr ⟨⟨s, hsB⟩, hgs.symm ▸ hps⟩
  obtain ⟨t, ht⟩ := K.isCompact.elim_finite_subcover
    (fun b : B ↦ (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum R)))
    (fun _ ↦ PrimeSpectrum.isOpen_basicOpen) hcov
  classical
  refine ⟨t.sup (fun b ↦ basic (g b)), TopologicalSpace.CompactOpens.ext ?_⟩
  change lift (ZariskiLattice.basicOpenSetSupport R) (t.sup (fun b ↦ basic (g b))) =
    (K : Set (PrimeSpectrum R))
  rw [map_finset_sup]
  have hsup : ∀ m : Finset B,
      m.sup (⇑(lift (ZariskiLattice.basicOpenSetSupport R)) ∘ fun b ↦ basic (g b)) =
        ⋃ b ∈ m, (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum R)) := fun m ↦ by
    induction m using Finset.induction_on with
    | empty => simp
    | insert a m' _ ih =>
      rw [Finset.sup_insert, Finset.set_biUnion_insert, Function.comp_apply, lift_basic, ih]; rfl
  rw [hsup t]; refine Set.Subset.antisymm (Set.iUnion₂_subset fun b _ ↦ ?_) ht
  have hgb : (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum R)) = b.1 := hg b
  rw [hgb, hK]; exact Set.subset_sUnion_of_mem b.2

end SpectralProperties

/-- Classical comparison theorem: `ZariskiLattice R` is canonically order-isomorphic to the poset
`TopologicalSpace.CompactOpens (PrimeSpectrum R)` of compact open subsets of `PrimeSpectrum R`. -/
noncomputable def orderIsoCompactOpens (R : Type u) [CommSemiring R] :
    ZariskiLattice R ≃o TopologicalSpace.CompactOpens (PrimeSpectrum R) :=
  { Equiv.ofBijective (toCompactOpens R) toCompactOpens_bijective with
    map_rel_iff' := toCompactOpens_le_iff }

section SpectralNaturality

variable {R : Type u} [CommSemiring R]

@[simp, grind =] theorem orderIsoCompactOpens_apply (u : ZariskiLattice R) :
    orderIsoCompactOpens R u = toCompactOpens R u := rfl

theorem coe_orderIsoCompactOpens (u : ZariskiLattice R) :
    (orderIsoCompactOpens R u : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.zeroLocus (radicalIdeal u))ᶜ := coe_toCompactOpens u

theorem orderIsoCompactOpens_basic (f : R) :
    orderIsoCompactOpens R (basic f) =
      ⟨⟨PrimeSpectrum.basicOpen f, PrimeSpectrum.isCompact_basicOpen f⟩,
        (PrimeSpectrum.basicOpen f).isOpen⟩ := toCompactOpens_basic f

/-- Naturality of `orderIsoCompactOpens` with respect to `PrimeSpectrum.comap` at the set level. -/
theorem coe_orderIsoCompactOpens_map {S : Type v} [CommSemiring S] (φ : R →+* S)
    (u : ZariskiLattice R) :
    (orderIsoCompactOpens S (map φ u) : Set (PrimeSpectrum S)) =
      PrimeSpectrum.comap φ ⁻¹' (orderIsoCompactOpens R u : Set (PrimeSpectrum R)) := by
  let preimageHom : BoundedLatticeHom (Set (PrimeSpectrum R)) (Set (PrimeSpectrum S)) :=
    { toFun := fun U ↦ PrimeSpectrum.comap φ ⁻¹' U
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }
  have heq : (lift (ZariskiLattice.basicOpenSetSupport S)).comp (map φ) =
      preimageHom.comp (lift (ZariskiLattice.basicOpenSetSupport R)) :=
    hom_ext fun f ↦ by
      ext p
      simp only [BoundedLatticeHom.comp_apply, map_basic, lift_basic]
      change p ∈ (PrimeSpectrum.basicOpen (φ f) : Set (PrimeSpectrum S)) ↔
        PrimeSpectrum.comap φ p ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))
      simp
  exact DFunLike.congr_fun heq u

/-- Naturality of `orderIsoCompactOpens` with respect to `PrimeSpectrum.comapCompactOpens`. -/
theorem orderIsoCompactOpens_map {S : Type v} [CommSemiring S] (φ : R →+* S)
    (u : ZariskiLattice R) :
    orderIsoCompactOpens S (map φ u) =
      PrimeSpectrum.comapCompactOpens φ (orderIsoCompactOpens R u) :=
  TopologicalSpace.CompactOpens.ext (coe_orderIsoCompactOpens_map φ u)

end SpectralNaturality

section IntBenchmarks

/-- In `ZariskiLattice ℤ`, `basic 2` is strictly below `⊤`. -/
theorem basic_two_int_ne_top : basic (2 : ℤ) ≠ ⊤ := by
  rw [Ne, basic_eq_top_iff, Int.isUnit_iff]; omega

/-- In `ZariskiLattice ℤ`, `basic 2` is strictly above `⊥`. -/
theorem basic_two_int_ne_bot : basic (2 : ℤ) ≠ ⊥ := by
  intro h
  have hrad := congrArg radicalIdeal h
  rw [radicalIdeal_basic, radicalIdeal_bot] at hrad
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp
    (hrad ▸ Ideal.le_radical (Ideal.subset_span rfl) : (2 : ℤ) ∈ nilradical ℤ)
  simp at hk

/-- Coprime integers `2` and `3` generate an open cover `D(2) ⊔ D(3) = ⊤` in `ZariskiLattice ℤ`. -/
theorem basic_two_sup_basic_three_int : basic (2 : ℤ) ⊔ basic (3 : ℤ) = ⊤ := by
  rw [basic_def, basic_def, ofList_sup_ofList, ofList_eq_top_iff]
  have h2 : (2 : ℤ) ∈ Ideal.span {x : ℤ | x ∈ ([2, 3] : List ℤ)} := Ideal.subset_span (by simp)
  have h3 : (3 : ℤ) ∈ Ideal.span {x : ℤ | x ∈ ([2, 3] : List ℤ)} := Ideal.subset_span (by simp)
  have h1 : (-1 : ℤ) * 2 + 3 = 1 := by norm_num
  rw [← h1]
  exact (Ideal.span {x : ℤ | x ∈ ([2, 3] : List ℤ)}).add_mem
    ((Ideal.span {x : ℤ | x ∈ ([2, 3] : List ℤ)}).mul_mem_left (-1) h2) h3

/-- Multiplicativity witness `D(6) = D(2) ⊓ D(3)` in `ZariskiLattice ℤ`. -/
theorem basic_six_int_eq_inf : basic (6 : ℤ) = basic (2 : ℤ) ⊓ basic (3 : ℤ) := by
  have h6 : (6 : ℤ) = 2 * 3 := by norm_num
  rw [h6, basic_mul]

end IntBenchmarks

end Ring.ZariskiLattice
