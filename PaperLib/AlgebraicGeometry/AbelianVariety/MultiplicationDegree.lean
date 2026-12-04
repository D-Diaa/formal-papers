/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTate
import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CubeTheorem

/-!
# Mumford's Multiplication-by-`n` Degree Theorem and Isogeny Degree Spectra

For abelian varieties over an arbitrary field `K`, this module develops (under standard Lean axioms)
the theory of multiplicative degree spectra (`IsMultiplicativeDegreeSpectrum`), prime-degree
reduction (`TFAE`), isogeny degree spectra `isogenyDegreeSpectrum A`, product homomorphisms
`prod.map`, and the product degree formula `degree (prod.map f g) = degree f * degree g`.

On top of this infrastructure, we prove Mumford's multiplication-by-`n` degree theorem
(`isIsogeny_and_degree_mulBy`, Weil 1948; Mumford 1970, *Abelian Varieties*, Ch. II §6 &
Ch. IV §19) unconditionally under standard Lean axioms via `MulDegree.CubeTheorem`, derive its
consequences (unconditional isogeny property and degree `|n|^{2g}` of `mulBy A n`, unconditional
duality `IsIsogeny.isIsogeny_dual` and dual degree formula `degree hf.dual = degree f ^ (2g - 1)`,
unconditional symmetry and equivalence relation for `AreIsogenous`, all-characteristic equivalence
`IsIsogeny f ↔ IsIso ((toIsogenyCategory K).map f)`, finiteness and rank of `n`-torsion group
schemes `torsion A n`, and membership of `n^{2g}` in `isogenyDegreeSpectrum A`), and establish
base-case witnesses (dimensions `0`, `1`, and `2`) together with hypothesis-sharpness
counterexamples (`n = 0` in positive dimension, and non-proper $\mathbb{G}_m$ over `ℚ` whose
`2`-torsion has cardinality `2 ≠ 4`).

## Main declarations

* `PaperLib.AlgebraicGeometry.AbelianVariety.IsMultiplicativeDegreeSpectrum`,
  `isMultiplicativeDegreeSpectrum_iff`, `IsMultiplicativeDegreeSpectrum.one_mem`,
  `IsMultiplicativeDegreeSpectrum.pos_of_mem`, `IsMultiplicativeDegreeSpectrum.mul_mem`,
  `IsMultiplicativeDegreeSpectrum.pow_mem`, `IsMultiplicativeDegreeSpectrum.zero_notMem`,
  `IsMultiplicativeDegreeSpectrum.all_ge_two_tfae`,
  `IsMultiplicativeDegreeSpectrum.all_ge_two_iff_prime`:
  multiplicative degree spectra of positive integers and prime-degree reduction.
* `PaperLib.AlgebraicGeometry.AbelianVariety.isogenyDegreeSpectrum`,
  `mem_isogenyDegreeSpectrum_iff`, `one_mem_isogenyDegreeSpectrum`,
  `pos_of_mem_isogenyDegreeSpectrum`, `mul_mem_isogenyDegreeSpectrum`,
  `pow_mem_isogenyDegreeSpectrum`, `isMultiplicativeDegreeSpectrum_isogenyDegreeSpectrum`,
  `isogenyDegreeSpectrum_eq_of_iso`, `isogenyDegreeSpectrum_of_dim_eq_zero`,
  `isogenyDegreeSpectrum_trivial`, `isogenyDegreeSpectrum_subset_baseChange`:
  the degree spectrum of self-isogenies of an abelian variety `A`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.prod.map`, `prod.map_fst`, `prod.map_snd`,
  `prod.map_id`, `prod.map_comp`, `prod.map_mulBy`, `prodMap_isIsogeny`, `degree_prodMap`,
  `prod_mem_isogenyDegreeSpectrum`, `isIsogeny_and_degree_mulBy_prod`: product homomorphisms and
  multiplicativity of isogeny degree on products.
* `PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_and_degree_mulBy`,
  `isIsogeny_mulBy_iff_of_forall_ne_zero`, `isFinite_and_finrank_torsion_of_mulBy`,
  `IsIsogeny.dual_properties_of_mulBy`, `areIsogenous_equivalence_of_forall_isIsogeny_mulBy`, and
  `mulBy_degree_consequences`:
  Mumford's multiplication-by-`n` degree theorem, structural bridges, and bundled consequences under
  standard Lean axioms.
* Base-case and sharpness witnesses (under standard Lean axioms):
  `isIsogeny_and_degree_mulBy_of_dim_eq_zero`,
  `isIsogeny_and_degree_mulBy_toAbelianVariety`,
  `exists_dim_two_isIsogeny_and_degree_mulBy`,
  `not_isIsogeny_mulBy_zero_of_dim_ne_zero`,
  `natCard_units_sq_eq_one`, `natCard_units_sq_eq_one_ne_four`.

## References

* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, 1948.
* D. Mumford, *Abelian Varieties*, Oxford University Press, 1970, Ch. II §6 & Ch. IV §19.
* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer, 1986, pp. 103–150, doi:10.1007/978-1-4613-8655-1_5.
* S. Lang, *Abelian Varieties*, Springer, 1983, doi:10.1007/978-1-4419-8534-7.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

noncomputable section

/-! ### Section 1 (under standard Lean axioms): Multiplicative degree spectra, prime reduction,
and product degrees -/

section DegreeSpectra

/-- A subset `S ⊆ ℕ` is a **multiplicative degree spectrum** if it contains `1`, consists strictly
of positive natural numbers, and is closed under multiplication. -/
def IsMultiplicativeDegreeSpectrum (S : Set ℕ) : Prop :=
  1 ∈ S ∧ (∀ d ∈ S, 0 < d) ∧ (∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ * d₂ ∈ S)

/-- Equivalence characterization of `IsMultiplicativeDegreeSpectrum S`. -/
@[grind =]
theorem isMultiplicativeDegreeSpectrum_iff (S : Set ℕ) :
    IsMultiplicativeDegreeSpectrum S ↔
      1 ∈ S ∧ (∀ d ∈ S, 0 < d) ∧ (∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ * d₂ ∈ S) :=
  Iff.rfl

/-- Every multiplicative degree spectrum contains `1`. -/
theorem IsMultiplicativeDegreeSpectrum.one_mem {S : Set ℕ}
    (hS : IsMultiplicativeDegreeSpectrum S) : 1 ∈ S :=
  hS.1

/-- Every element of a multiplicative degree spectrum is strictly positive. -/
theorem IsMultiplicativeDegreeSpectrum.pos_of_mem {S : Set ℕ}
    (hS : IsMultiplicativeDegreeSpectrum S) {d : ℕ} (hd : d ∈ S) : 0 < d :=
  hS.2.1 d hd

/-- Every multiplicative degree spectrum is closed under multiplication. -/
theorem IsMultiplicativeDegreeSpectrum.mul_mem {S : Set ℕ}
    (hS : IsMultiplicativeDegreeSpectrum S) {d₁ d₂ : ℕ} (h₁ : d₁ ∈ S) (h₂ : d₂ ∈ S) :
    d₁ * d₂ ∈ S :=
  hS.2.2 d₁ h₁ d₂ h₂

/-- Zero never belongs to a multiplicative degree spectrum. -/
theorem IsMultiplicativeDegreeSpectrum.zero_notMem {S : Set ℕ}
    (hS : IsMultiplicativeDegreeSpectrum S) : 0 ∉ S :=
  fun h0 ↦ lt_irrefl 0 (hS.pos_of_mem h0)

/-- Every multiplicative degree spectrum is closed under natural-number powers. -/
theorem IsMultiplicativeDegreeSpectrum.pow_mem {S : Set ℕ}
    (hS : IsMultiplicativeDegreeSpectrum S) {d : ℕ} (hd : d ∈ S) (k : ℕ) :
    d ^ k ∈ S := by
  induction k with
  | zero => simpa using hS.one_mem
  | succ k ih =>
    rw [pow_succ]
    exact hS.mul_mem ih hd

/-- **Prime-degree reduction (`TFAE`).** For any multiplicative degree spectrum `S ⊆ ℕ`, the
following three statements are equivalent:
1. `S` contains every integer `d ≥ 2`;
2. `S` contains every prime number `p`;
3. `S` contains every positive integer `d ≥ 1`. -/
theorem IsMultiplicativeDegreeSpectrum.all_ge_two_tfae {S : Set ℕ}
    (hS : IsMultiplicativeDegreeSpectrum S) :
    List.TFAE [∀ d ≥ 2, d ∈ S, ∀ p : ℕ, p.Prime → p ∈ S, ∀ d ≥ 1, d ∈ S] := by
  tfae_have 1 → 2 := fun h p hp ↦ h p hp.two_le
  tfae_have 2 → 3 := by
    intro hprime d hd
    induction d using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hd with rfl | hn2
      · exact hS.one_mem
      · have hn1 : n ≠ 1 := by omega
        have hp_prime : n.minFac.Prime := Nat.minFac_prime hn1
        obtain ⟨m, hm_eq⟩ := Nat.minFac_dvd n
        have hp_ge2 : 2 ≤ n.minFac := hp_prime.two_le
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hmzero : m = 0 := by omega
          subst hmzero
          omega
        have hm_lt : m < n := by nlinarith
        rw [hm_eq]
        exact hS.mul_mem (hprime n.minFac hp_prime) (ih m hm_lt hm_pos)
  tfae_have 3 → 1 := fun h d hd ↦ h d (by omega)
  tfae_finish

/-- A multiplicative degree spectrum contains every integer `d ≥ 2` if and only if it contains
every prime number. -/
theorem IsMultiplicativeDegreeSpectrum.all_ge_two_iff_prime {S : Set ℕ}
    (hS : IsMultiplicativeDegreeSpectrum S) :
    (∀ d ≥ 2, d ∈ S) ↔ ∀ p : ℕ, p.Prime → p ∈ S :=
  hS.all_ge_two_tfae.out 1 2

/-- Positive witness: `{d : ℕ | 0 < d}` is a multiplicative degree spectrum. -/
theorem isMultiplicativeDegreeSpectrum_pos :
    IsMultiplicativeDegreeSpectrum {d : ℕ | 0 < d} :=
  ⟨Nat.zero_lt_one, fun _ hd ↦ hd, fun _ h₁ _ h₂ ↦ Nat.mul_pos h₁ h₂⟩

/-- Non-tautology witness: `∅ : Set ℕ` is not a multiplicative degree spectrum. -/
theorem not_isMultiplicativeDegreeSpectrum_empty :
    ¬ IsMultiplicativeDegreeSpectrum (∅ : Set ℕ) :=
  fun h ↦ h.one_mem

/-- Non-tautology witness: `Set.univ : Set ℕ` is not a multiplicative degree spectrum because
`0 ∈ Set.univ`. -/
theorem not_isMultiplicativeDegreeSpectrum_univ :
    ¬ IsMultiplicativeDegreeSpectrum (Set.univ : Set ℕ) :=
  fun h ↦ h.zero_notMem (Set.mem_univ 0)

end DegreeSpectra

section IsogenyDegreeSpectrum

variable {K : Type u} [Field K]

/-- The **isogeny degree spectrum** of an abelian variety `A` over `K`: the set of degrees
`degree f` realized by self-isogenies `f : A ⟶ A`. -/
def isogenyDegreeSpectrum (A : AbelianVariety K) : Set ℕ :=
  {d : ℕ | ∃ f : A ⟶ A, IsIsogeny f ∧ degree f = d}

/-- Membership characterization for `isogenyDegreeSpectrum A`. -/
@[grind =]
theorem mem_isogenyDegreeSpectrum_iff (A : AbelianVariety K) {d : ℕ} :
    d ∈ isogenyDegreeSpectrum A ↔ ∃ f : A ⟶ A, IsIsogeny f ∧ degree f = d :=
  Iff.rfl

/-- `1` lies in `isogenyDegreeSpectrum A`, realized by the identity endomorphism `𝟙 A`. -/
theorem one_mem_isogenyDegreeSpectrum (A : AbelianVariety K) :
    1 ∈ isogenyDegreeSpectrum A :=
  ⟨𝟙 A, isIsogeny_id A, degree_id A⟩

/-- Every degree in `isogenyDegreeSpectrum A` is strictly positive. -/
theorem pos_of_mem_isogenyDegreeSpectrum {A : AbelianVariety K} {d : ℕ}
    (hd : d ∈ isogenyDegreeSpectrum A) : 0 < d := by
  obtain ⟨f, hf, rfl⟩ := hd
  exact IsIsogeny.degree_pos hf

/-- The isogeny degree spectrum `isogenyDegreeSpectrum A` is closed under multiplication, via
composition of self-isogenies. -/
theorem mul_mem_isogenyDegreeSpectrum {A : AbelianVariety K} {d₁ d₂ : ℕ}
    (h₁ : d₁ ∈ isogenyDegreeSpectrum A) (h₂ : d₂ ∈ isogenyDegreeSpectrum A) :
    d₁ * d₂ ∈ isogenyDegreeSpectrum A := by
  obtain ⟨f₁, hf₁, rfl⟩ := h₁
  obtain ⟨f₂, hf₂, rfl⟩ := h₂
  exact ⟨f₁ ≫ f₂, hf₁.comp hf₂, IsIsogeny.degree_comp hf₁ hf₂⟩

/-- The isogeny degree spectrum `isogenyDegreeSpectrum A` is a multiplicative degree spectrum. -/
theorem isMultiplicativeDegreeSpectrum_isogenyDegreeSpectrum (A : AbelianVariety K) :
    IsMultiplicativeDegreeSpectrum (isogenyDegreeSpectrum A) :=
  ⟨one_mem_isogenyDegreeSpectrum A,
    fun _ hd ↦ pos_of_mem_isogenyDegreeSpectrum hd,
    fun _ h₁ _ h₂ ↦ mul_mem_isogenyDegreeSpectrum h₁ h₂⟩

/-- The isogeny degree spectrum `isogenyDegreeSpectrum A` is closed under natural-number powers. -/
theorem pow_mem_isogenyDegreeSpectrum {A : AbelianVariety K} {d : ℕ}
    (hd : d ∈ isogenyDegreeSpectrum A) (k : ℕ) :
    d ^ k ∈ isogenyDegreeSpectrum A :=
  (isMultiplicativeDegreeSpectrum_isogenyDegreeSpectrum A).pow_mem hd k

/-- Isomorphic abelian varieties have identical isogeny degree spectra. -/
theorem isogenyDegreeSpectrum_eq_of_iso {A B : AbelianVariety K} (e : A ≅ B) :
    isogenyDegreeSpectrum A = isogenyDegreeSpectrum B := by
  have hsub : ∀ {X Y : AbelianVariety K}, (X ≅ Y) →
      isogenyDegreeSpectrum X ⊆ isogenyDegreeSpectrum Y := by
    intro X Y e' d ⟨f, hf, hdeg⟩
    have hinv : IsIsogeny e'.inv := isIsogeny_of_isIso e'.inv
    have hhom : IsIsogeny e'.hom := isIsogeny_of_isIso e'.hom
    refine ⟨e'.inv ≫ f ≫ e'.hom, hinv.comp (hf.comp hhom), ?_⟩
    rw [IsIsogeny.degree_comp hinv (hf.comp hhom), IsIsogeny.degree_comp hf hhom,
      degree_of_isIso e'.inv, degree_of_isIso e'.hom, Nat.one_mul, Nat.mul_one, hdeg]
  exact Set.Subset.antisymm (hsub e) (hsub e.symm)

/-- On any zero-dimensional abelian variety, the isogeny degree spectrum is `{1}`. -/
theorem isogenyDegreeSpectrum_of_dim_eq_zero {A : AbelianVariety K} (h : A.dim = 0) :
    isogenyDegreeSpectrum A = {1} := by
  ext d
  simp only [mem_isogenyDegreeSpectrum_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨f, _, hdeg⟩ ↦ ?_, fun hd ↦ hd ▸ one_mem_isogenyDegreeSpectrum A⟩
  have hfz : f = 𝟙 A := ((isZero_iff_dim_eq_zero A).mpr h).eq_of_src f (𝟙 A)
  rw [← hdeg, hfz, degree_id]

variable (K) in
/-- The trivial abelian variety `trivial K` has isogeny degree spectrum `{1}`. -/
theorem isogenyDegreeSpectrum_trivial :
    isogenyDegreeSpectrum (trivial K) = {1} :=
  isogenyDegreeSpectrum_of_dim_eq_zero (dim_trivial K)

/-- Base change along any field extension `K → L` preserves membership in the isogeny degree
spectrum. -/
theorem isogenyDegreeSpectrum_subset_baseChange (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] :
    isogenyDegreeSpectrum A ⊆ isogenyDegreeSpectrum (A.baseChange L) := by
  rintro d ⟨f, hf, rfl⟩
  exact ⟨Hom.baseChange f L, hf.baseChange L, IsIsogeny.degree_baseChange hf L⟩

end IsogenyDegreeSpectrum

section ProductDegree

variable {K : Type u} [Field K]

/-- The product homomorphism `f × g : A₁.prod A₂ ⟶ B₁.prod B₂` induced by homomorphisms
`f : A₁ ⟶ B₁` and `g : A₂ ⟶ B₂` of abelian varieties. -/
@[expose]
def prod.map {A₁ B₁ A₂ B₂ : AbelianVariety K} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    A₁.prod A₂ ⟶ B₁.prod B₂ :=
  AbelianVariety.prod.lift (AbelianVariety.prod.fst A₁ A₂ ≫ f) (AbelianVariety.prod.snd A₁ A₂ ≫ g)

/-- Defining equation of `prod.map` via `AbelianVariety.prod.lift`. -/
theorem prod.map_def {A₁ B₁ A₂ B₂ : AbelianVariety K} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    prod.map f g =
      AbelianVariety.prod.lift (AbelianVariety.prod.fst A₁ A₂ ≫ f)
        (AbelianVariety.prod.snd A₁ A₂ ≫ g) := by
  rw [prod.map]

@[reassoc (attr := simp)]
theorem prod.map_fst {A₁ B₁ A₂ B₂ : AbelianVariety K} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    prod.map f g ≫ AbelianVariety.prod.fst B₁ B₂ = AbelianVariety.prod.fst A₁ A₂ ≫ f := by
  rw [prod.map_def, AbelianVariety.prod.lift_fst]

@[reassoc (attr := simp)]
theorem prod.map_snd {A₁ B₁ A₂ B₂ : AbelianVariety K} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    prod.map f g ≫ AbelianVariety.prod.snd B₁ B₂ = AbelianVariety.prod.snd A₁ A₂ ≫ g := by
  rw [prod.map_def, AbelianVariety.prod.lift_snd]

@[simp]
theorem prod.map_id (A₁ A₂ : AbelianVariety K) :
    prod.map (𝟙 A₁) (𝟙 A₂) = 𝟙 (A₁.prod A₂) := by
  apply AbelianVariety.prod.hom_ext <;> simp

@[simp]
theorem prod.map_comp {A₁ B₁ C₁ A₂ B₂ C₂ : AbelianVariety K}
    (f₁ : A₁ ⟶ B₁) (g₁ : A₂ ⟶ B₂) (f₂ : B₁ ⟶ C₁) (g₂ : B₂ ⟶ C₂) :
    prod.map f₁ g₁ ≫ prod.map f₂ g₂ = prod.map (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply AbelianVariety.prod.hom_ext <;> simp

/-- Multiplication by `n : ℤ` on a product `A.prod B` is the product homomorphism
`prod.map (mulBy A n) (mulBy B n)`. -/
theorem prod.map_mulBy (A B : AbelianVariety K) (n : ℤ) :
    prod.map (mulBy A n) (mulBy B n) = mulBy (A.prod B) n := by
  apply AbelianVariety.prod.hom_ext
  · rw [prod.map_fst, mulBy_comp]
  · rw [prod.map_snd, mulBy_comp]

private lemma isPullback_prod_fst_snd (A B : AbelianVariety K) :
    IsPullback (Hom.toSchemeHom (AbelianVariety.prod.fst A B))
      (Hom.toSchemeHom (AbelianVariety.prod.snd A B))
      A.toOver.hom B.toOver.hom := by
  refine IsPullback.of_iso (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom)
    (eqToIso (prod_toScheme A B)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    (by simp) (by simp)
  · simp only [Iso.symm_hom, eqToIso.inv, Iso.refl_hom, Category.comp_id]
    have h := congrArg Over.Hom.left (AbelianVariety.prod.toOverHom_fst A B)
    simp only [Over.comp_left, Over.eqToHom_left, Over.fst_left] at h
    change pullback.fst A.toOver.hom B.toOver.hom =
      eqToHom (prod_toScheme A B).symm ≫ (Hom.toOverHom (AbelianVariety.prod.fst A B)).left
    rw [h, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  · simp only [Iso.symm_hom, eqToIso.inv, Iso.refl_hom, Category.comp_id]
    have h := congrArg Over.Hom.left (AbelianVariety.prod.toOverHom_snd A B)
    simp only [Over.comp_left, Over.eqToHom_left, Over.snd_left] at h
    change pullback.snd A.toOver.hom B.toOver.hom =
      eqToHom (prod_toScheme A B).symm ≫ (Hom.toOverHom (AbelianVariety.prod.snd A B)).left
    rw [h, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma isPullback_prodMap_id_right {A₁ B₁ : AbelianVariety K}
    (f : A₁ ⟶ B₁) (A₂ : AbelianVariety K) :
    IsPullback (Hom.toSchemeHom (prod.map f (𝟙 A₂)))
      (Hom.toSchemeHom (AbelianVariety.prod.fst A₁ A₂))
      (Hom.toSchemeHom (AbelianVariety.prod.fst B₁ A₂)) (Hom.toSchemeHom f) := by
  have houter : IsPullback
      (Hom.toSchemeHom (prod.map f (𝟙 A₂)) ≫ Hom.toSchemeHom (AbelianVariety.prod.snd B₁ A₂))
      (Hom.toSchemeHom (AbelianVariety.prod.fst A₁ A₂))
      A₂.toOver.hom
      (Hom.toSchemeHom f ≫ B₁.toOver.hom) := by
    rw [← Hom.toSchemeHom_comp, prod.map_snd, Category.comp_id, Hom.toSchemeHom_comp_hom]
    exact (isPullback_prod_fst_snd A₁ A₂).flip
  have hcomm : Hom.toSchemeHom (prod.map f (𝟙 A₂)) ≫
      Hom.toSchemeHom (AbelianVariety.prod.fst B₁ A₂) =
      Hom.toSchemeHom (AbelianVariety.prod.fst A₁ A₂) ≫ Hom.toSchemeHom f := by
    rw [← Hom.toSchemeHom_comp, prod.map_fst, Hom.toSchemeHom_comp]
  exact IsPullback.of_right houter hcomm (isPullback_prod_fst_snd B₁ A₂).flip

private lemma isPullback_prodMap_id_left (B₁ : AbelianVariety K) {A₂ B₂ : AbelianVariety K}
    (g : A₂ ⟶ B₂) :
    IsPullback (Hom.toSchemeHom (prod.map (𝟙 B₁) g))
      (Hom.toSchemeHom (AbelianVariety.prod.snd B₁ A₂))
      (Hom.toSchemeHom (AbelianVariety.prod.snd B₁ B₂)) (Hom.toSchemeHom g) := by
  have houter : IsPullback
      (Hom.toSchemeHom (prod.map (𝟙 B₁) g) ≫ Hom.toSchemeHom (AbelianVariety.prod.fst B₁ B₂))
      (Hom.toSchemeHom (AbelianVariety.prod.snd B₁ A₂))
      B₁.toOver.hom
      (Hom.toSchemeHom g ≫ B₂.toOver.hom) := by
    rw [← Hom.toSchemeHom_comp, prod.map_fst, Category.comp_id, Hom.toSchemeHom_comp_hom]
    exact isPullback_prod_fst_snd B₁ A₂
  have hcomm : Hom.toSchemeHom (prod.map (𝟙 B₁) g) ≫
      Hom.toSchemeHom (AbelianVariety.prod.snd B₁ B₂) =
      Hom.toSchemeHom (AbelianVariety.prod.snd B₁ A₂) ≫ Hom.toSchemeHom g := by
    rw [← Hom.toSchemeHom_comp, prod.map_snd, Hom.toSchemeHom_comp]
  exact IsPullback.of_right houter hcomm (isPullback_prod_fst_snd B₁ B₂)

private lemma isIsogeny_prodMap_id_right {A₁ B₁ : AbelianVariety K}
    {f : A₁ ⟶ B₁} (hf : IsIsogeny f) (A₂ : AbelianVariety K) :
    IsIsogeny (prod.map f (𝟙 A₂)) := by
  have hpb := isPullback_prodMap_id_right f A₂
  rw [isIsogeny_iff]
  exact ⟨MorphismProperty.of_isPullback hpb.flip hf.isFinite,
    MorphismProperty.of_isPullback hpb.flip hf.surjective⟩

private lemma isIsogeny_prodMap_id_left (B₁ : AbelianVariety K) {A₂ B₂ : AbelianVariety K}
    {g : A₂ ⟶ B₂} (hg : IsIsogeny g) :
    IsIsogeny (prod.map (𝟙 B₁) g) := by
  have hpb := isPullback_prodMap_id_left B₁ g
  rw [isIsogeny_iff]
  exact ⟨MorphismProperty.of_isPullback hpb.flip hg.isFinite,
    MorphismProperty.of_isPullback hpb.flip hg.surjective⟩

private lemma degree_prodMap_id_right {A₁ B₁ : AbelianVariety K}
    {f : A₁ ⟶ B₁} (hf : IsIsogeny f) (A₂ : AbelianVariety K) :
    degree (prod.map f (𝟙 A₂)) = degree f := by
  have hpb := isPullback_prodMap_id_right f A₂
  have hmap := isIsogeny_prodMap_id_right hf A₂
  have : IsFinite (Hom.toSchemeHom f) := hf.isFinite
  have : Flat (Hom.toSchemeHom f) := IsIsogeny.flat hf
  rw [← IsIsogeny.finrank_toSchemeHom hmap (B₁.prod A₂).zeroPoint,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb.flip, IsIsogeny.finrank_toSchemeHom hf]

private lemma degree_prodMap_id_left (B₁ : AbelianVariety K) {A₂ B₂ : AbelianVariety K}
    {g : A₂ ⟶ B₂} (hg : IsIsogeny g) :
    degree (prod.map (𝟙 B₁) g) = degree g := by
  have hpb := isPullback_prodMap_id_left B₁ g
  have hmap := isIsogeny_prodMap_id_left B₁ hg
  have : IsFinite (Hom.toSchemeHom g) := hg.isFinite
  have : Flat (Hom.toSchemeHom g) := IsIsogeny.flat hg
  rw [← IsIsogeny.finrank_toSchemeHom hmap (B₁.prod B₂).zeroPoint,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb.flip, IsIsogeny.finrank_toSchemeHom hg]

/-- **Product of isogenies (under standard Lean axioms).** If `f : A₁ ⟶ B₁` and `g : A₂ ⟶ B₂` are
isogenies of
abelian varieties, then `prod.map f g : A₁.prod A₂ ⟶ B₁.prod B₂` is an isogeny. -/
theorem prodMap_isIsogeny {A₁ B₁ A₂ B₂ : AbelianVariety K}
    {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    IsIsogeny (prod.map f g) := by
  have hfac : prod.map f g = prod.map f (𝟙 A₂) ≫ prod.map (𝟙 B₁) g := by
    rw [prod.map_comp, Category.comp_id, Category.id_comp]
  rw [hfac]
  exact (isIsogeny_prodMap_id_right hf A₂).comp (isIsogeny_prodMap_id_left B₁ hg)

/-- **Product degree formula (under standard Lean axioms).** For any isogenies `f : A₁ ⟶ B₁` and
`g : A₂ ⟶ B₂`,
the product isogeny `prod.map f g : A₁.prod A₂ ⟶ B₁.prod B₂` has degree `degree f * degree g`. -/
theorem degree_prodMap {A₁ B₁ A₂ B₂ : AbelianVariety K}
    {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    degree (prod.map f g) = degree f * degree g := by
  have hfac : prod.map f g = prod.map f (𝟙 A₂) ≫ prod.map (𝟙 B₁) g := by
    rw [prod.map_comp, Category.comp_id, Category.id_comp]
  rw [hfac,
    IsIsogeny.degree_comp (isIsogeny_prodMap_id_right hf A₂) (isIsogeny_prodMap_id_left B₁ hg),
    degree_prodMap_id_right hf A₂, degree_prodMap_id_left B₁ hg]

/-- If `d₁ ∈ isogenyDegreeSpectrum A` and `d₂ ∈ isogenyDegreeSpectrum B`, then
`d₁ * d₂ ∈ isogenyDegreeSpectrum (A.prod B)`. -/
theorem prod_mem_isogenyDegreeSpectrum {A B : AbelianVariety K} {d₁ d₂ : ℕ}
    (h₁ : d₁ ∈ isogenyDegreeSpectrum A) (h₂ : d₂ ∈ isogenyDegreeSpectrum B) :
    d₁ * d₂ ∈ isogenyDegreeSpectrum (A.prod B) := by
  obtain ⟨f, hf, rfl⟩ := h₁
  obtain ⟨g, hg, rfl⟩ := h₂
  exact ⟨prod.map f g, prodMap_isIsogeny hf hg, degree_prodMap hf hg⟩

/-- **Product compatibility for `[n]` (under standard Lean axioms).** Whenever `[n]_A` and `[n]_B`
are isogenies,
`[n]_{A × B}` is an isogeny of degree `degree (mulBy A n) * degree (mulBy B n)`. -/
theorem isIsogeny_and_degree_mulBy_prod {A B : AbelianVariety K} {n : ℤ}
    (hA : IsIsogeny (mulBy A n)) (hB : IsIsogeny (mulBy B n)) :
    IsIsogeny (mulBy (A.prod B) n) ∧
      degree (mulBy (A.prod B) n) = degree (mulBy A n) * degree (mulBy B n) := by
  rw [← prod.map_mulBy A B n]
  exact ⟨prodMap_isIsogeny hA hB, degree_prodMap hA hB⟩

end ProductDegree

/-! ### Section 2 (under standard Lean axioms): Mumford's Multiplication-by-`n` Degree Theorem -/

section MultiplicationDegreeMegatheorem

/-- **Mumford's multiplication-by-`n` degree theorem** (Weil 1948, *Variétés abéliennes et courbes
algébriques*; Mumford 1970, *Abelian Varieties*, Ch. II §6 & Ch. IV §19): for every abelian variety
`A` of dimension `g = Module.finrank K A.TangentSpace` over an arbitrary field `K` and every
nonzero integer `n ≠ 0`, multiplication by `n` is an isogeny of degree `|n|^{2g}`. -/
theorem isIsogeny_and_degree_mulBy {K : Type u} [Field K]
    (A : AbelianVariety K) {n : ℤ} (hn : n ≠ 0) :
    IsIsogeny (mulBy A n) ∧
      degree (mulBy A n) = n.natAbs ^ (2 * Module.finrank K A.TangentSpace) :=
  isIsogeny_and_degree_mulBy_proof A hn

/-- Characterization (under standard Lean axioms) of `IsIsogeny (mulBy A n)` given that `mulBy A m`
is an isogeny for
every nonzero integer `m ≠ 0`. -/
theorem isIsogeny_mulBy_iff_of_forall_ne_zero {K : Type u} [Field K]
    {A : AbelianVariety K} (h : ∀ {m : ℤ}, m ≠ 0 → IsIsogeny (mulBy A m)) (n : ℤ) :
    IsIsogeny (mulBy A n) ↔ A.dim = 0 ∨ n ≠ 0 := by
  refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
  · by_cases hn : n = 0
    · left
      rw [hn] at h'
      exact (isIsogeny_mulBy_zero_iff A).mp h'
    · exact Or.inr hn
  · rcases h' with h0 | hn
    · rw [mulBy_eq_id_of_dim_eq_zero h0 n]
      exact isIsogeny_id A
    · exact h hn

/-- Under standard Lean axioms, torsion finiteness and local-rank formula from `IsIsogeny (mulBy A
n)` and
`degree (mulBy A n) = |n|^{2g}`. -/
theorem isFinite_and_finrank_torsion_of_mulBy {K : Type u} [Field K]
    {A : AbelianVariety K} {n : ℤ}
    (h : IsIsogeny (mulBy A n) ∧
      degree (mulBy A n) = n.natAbs ^ (2 * Module.finrank K A.TangentSpace)) :
    IsFinite (torsion A n).X.hom ∧
      ∀ s : Spec (.of K), (torsion A n).X.hom.finrank s =
        n.natAbs ^ (2 * Module.finrank K A.TangentSpace) := by
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [torsion_eq_ker_mulBy]
    exact ((isIsogeny_iff_isFinite_ker_and_dim_eq (mulBy A n)).mp h.1).1
  · rw [torsion_eq_ker_mulBy, ker_def, ← GroupScheme.degree_apply (Hom.toGrpHom (mulBy A n)) s,
      groupScheme_degree_eq_degree, h.2]

/-- Under standard Lean axioms, dual-isogeny package for `f : A ⟶ B` given the
multiplication-by-`degree f` theorem on
`A` and `B`: `hf.dual` is an isogeny, has degree `d^{2g - 1}` when `A.dim ≠ 0`, and its two
composites with `f` have degree `d^{2g}`. -/
theorem IsIsogeny.dual_properties_of_mulBy {K : Type u} [Field K] {A B : AbelianVariety K}
    {f : A ⟶ B} (hf : IsIsogeny f)
    (hA : IsIsogeny (mulBy A (degree f)) ∧
      degree (mulBy A (degree f)) = (degree f : ℤ).natAbs ^ (2 * Module.finrank K A.TangentSpace))
    (hB : IsIsogeny (mulBy B (degree f)) ∧
      degree (mulBy B (degree f)) = (degree f : ℤ).natAbs ^ (2 * Module.finrank K B.TangentSpace)) :
    IsIsogeny (IsIsogeny.dual hf) ∧
      (A.dim ≠ 0 →
        degree (IsIsogeny.dual hf) = degree f ^ (2 * Module.finrank K A.TangentSpace - 1)) ∧
      degree (f ≫ IsIsogeny.dual hf) = degree f ^ (2 * Module.finrank K A.TangentSpace) ∧
      degree (IsIsogeny.dual hf ≫ f) = degree f ^ (2 * Module.finrank K B.TangentSpace) := by
  have : IsFinite (Hom.toSchemeHom (mulBy B (degree f))) := hB.1.isFinite
  refine ⟨IsIsogeny.isIsogeny_dual_of_isFinite_mulBy hf, fun hA0 ↦ ?_, ?_, ?_⟩
  · have hpos : 1 ≤ 2 * Module.finrank K A.TangentSpace := by
      have hfin : 1 ≤ Module.finrank K A.TangentSpace :=
        Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hA0 (by rw [← finrank_tangentSpace_eq_dim, h0]; rfl)
      omega
    refine IsIsogeny.degree_dual_of_isFinite_mulBy hf ?_
    rw [hA.2, Int.natAbs_natCast, ← pow_succ', Nat.sub_add_cancel hpos]
  · rw [IsIsogeny.comp_dual, hA.2, Int.natAbs_natCast]
  · rw [IsIsogeny.dual_comp, hB.2, Int.natAbs_natCast]

/-- Under standard Lean axioms, equivalence-relation status of `AreIsogenous` given that every
nonzero multiplication
map is an isogeny. -/
theorem areIsogenous_equivalence_of_forall_isIsogeny_mulBy {K : Type u} [Field K]
    (h : ∀ (X : AbelianVariety K) {n : ℤ}, n ≠ 0 → IsIsogeny (mulBy X n)) :
    Equivalence (AreIsogenous (K := K)) where
  refl := areIsogenous_refl
  symm {A B} hab := by
    obtain ⟨f, hf⟩ := (areIsogenous_iff A B).mp hab
    have hd : (degree f : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (IsIsogeny.degree_pos hf).ne'
    have : IsFinite (Hom.toSchemeHom (mulBy B (degree f))) := (h B hd).isFinite
    exact (areIsogenous_iff B A).mpr
      ⟨IsIsogeny.dual hf, IsIsogeny.isIsogeny_dual_of_isFinite_mulBy hf⟩
  trans := AreIsogenous.trans

/-- Bundled consequences under standard Lean axioms of Mumford's multiplication-by-`n` degree
theorem (`isIsogeny_and_degree_mulBy`) over an arbitrary field `K`:
1. `IsIsogeny (mulBy A n) ↔ A.dim = 0 ∨ n ≠ 0`;
2. for every `n ≠ 0`, `degree (mulBy A n) = |n|^{2g}`, `torsion A n` is finite over `Spec K`, and
   its local rank at every point equals `|n|^{2g}`;
3. for every `n > 0`, `n^{2g} ∈ isogenyDegreeSpectrum A`;
4. for every isogeny `f : A ⟶ B`, `IsIsogeny.dual hf` is an isogeny of degree `d^{2g - 1}` (when
   `A.dim ≠ 0`) and the composites `f ≫ IsIsogeny.dual hf` and `IsIsogeny.dual hf ≫ f` have degree
   `d^{2g}`;
5. `AreIsogenous` is an equivalence relation on `AbelianVariety K`;
6. arbitrary-characteristic characterization `IsIsogeny f ↔ IsIso ((toIsogenyCategory K).map f)`. -/
theorem mulBy_degree_consequences (K : Type u) [Field K] :
    (∀ (A : AbelianVariety K) (n : ℤ), IsIsogeny (mulBy A n) ↔ A.dim = 0 ∨ n ≠ 0) ∧
    (∀ (A : AbelianVariety K) {n : ℤ}, n ≠ 0 →
      degree (mulBy A n) = n.natAbs ^ (2 * Module.finrank K A.TangentSpace) ∧
      IsFinite (torsion A n).X.hom ∧
      ∀ s : Spec (.of K), (torsion A n).X.hom.finrank s =
        n.natAbs ^ (2 * Module.finrank K A.TangentSpace)) ∧
    (∀ (A : AbelianVariety K) {n : ℕ}, 0 < n →
      n ^ (2 * Module.finrank K A.TangentSpace) ∈ isogenyDegreeSpectrum A) ∧
    (∀ {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f),
      IsIsogeny (IsIsogeny.dual hf) ∧
      (A.dim ≠ 0 →
        degree (IsIsogeny.dual hf) = degree f ^ (2 * Module.finrank K A.TangentSpace - 1)) ∧
      degree (f ≫ IsIsogeny.dual hf) = degree f ^ (2 * Module.finrank K A.TangentSpace) ∧
      degree (IsIsogeny.dual hf ≫ f) = degree f ^ (2 * Module.finrank K B.TangentSpace)) ∧
    Equivalence (AreIsogenous (K := K)) ∧
    (∀ {A B : AbelianVariety K} (f : A ⟶ B),
      IsIsogeny f ↔ IsIso ((toIsogenyCategory K).map f)) :=
  ⟨fun A n ↦ isIsogeny_mulBy_iff_of_forall_ne_zero (fun hn ↦ (isIsogeny_and_degree_mulBy A hn).1) n,
   fun A {_} hn ↦
     let hm := isIsogeny_and_degree_mulBy A hn
     ⟨hm.2, isFinite_and_finrank_torsion_of_mulBy hm⟩,
   fun A {n} hn ↦
     let hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
     let hm := isIsogeny_and_degree_mulBy A hn'
     ⟨mulBy A n, hm.1, by rw [hm.2, Int.natAbs_natCast]⟩,
   fun {A B _} hf ↦
     let hd : (degree _ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (IsIsogeny.degree_pos hf).ne'
     IsIsogeny.dual_properties_of_mulBy hf
       (isIsogeny_and_degree_mulBy A hd) (isIsogeny_and_degree_mulBy B hd),
   areIsogenous_equivalence_of_forall_isIsogeny_mulBy
     (fun X {_} hn ↦ (isIsogeny_and_degree_mulBy X hn).1),
   fun {A B} f ↦
     (isIso_map_toIsogenyCategory_iff_of_isIsogeny_mulBy f
       (fun _ hn ↦ (isIsogeny_and_degree_mulBy A (Int.natCast_ne_zero.mpr hn.ne')).1)
       (fun _ hn ↦ (isIsogeny_and_degree_mulBy B (Int.natCast_ne_zero.mpr hn.ne')).1)).symm⟩

end MultiplicationDegreeMegatheorem

/-! ### Section 3 (under standard Lean axioms): Base-case witnesses and hypothesis-sharpness
counterexamples -/

section BaseCasesAndSharpness

/-- **Base case (under standard Lean axioms) (dimension `0`):** on any `0`-dimensional abelian
variety `A` over an
arbitrary field `K`, multiplication by every integer `n` is an isogeny of degree
`1 = n.natAbs ^ (2 * Module.finrank K A.TangentSpace)`. -/
theorem isIsogeny_and_degree_mulBy_of_dim_eq_zero {K : Type u} [Field K]
    {A : AbelianVariety K} (h : A.dim = 0) (n : ℤ) :
    IsIsogeny (mulBy A n) ∧
      degree (mulBy A n) = n.natAbs ^ (2 * Module.finrank K A.TangentSpace) := by
  have hfin : Module.finrank K A.TangentSpace = 0 := by
    have h' : (Module.finrank K A.TangentSpace : WithBot ℕ∞) = 0 := by
      rw [finrank_tangentSpace_eq_dim, h]
    exact_mod_cast h'
  rw [mulBy_eq_id_of_dim_eq_zero h n, hfin, mul_zero, pow_zero]
  exact ⟨isIsogeny_id A, degree_id A⟩

/-- **Base case (under standard Lean axioms) (dimension `1`):** on the abelian variety
`W.toAbelianVariety` attached to
any elliptic Weierstrass curve `W` over an arbitrary field `K` and for any nonzero integer `n ≠ 0`,
`mulBy W.toAbelianVariety n` is an isogeny of degree
`n.natAbs ^ (2 * Module.finrank K W.toAbelianVariety.TangentSpace)`. -/
theorem isIsogeny_and_degree_mulBy_toAbelianVariety {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) :
    IsIsogeny (mulBy W.toAbelianVariety n) ∧
      degree (mulBy W.toAbelianVariety n) =
        n.natAbs ^ (2 * Module.finrank K W.toAbelianVariety.TangentSpace) := by
  have hfin : Module.finrank K W.toAbelianVariety.TangentSpace = 1 := by
    have h' : (Module.finrank K W.toAbelianVariety.TangentSpace : WithBot ℕ∞) = 1 := by
      rw [finrank_tangentSpace_eq_dim, W.dim_toAbelianVariety]
    exact_mod_cast h'
  rw [hfin, Nat.mul_one]
  exact ⟨isIsogeny_mulBy_toAbelianVariety W hn, degree_mulBy_toAbelianVariety W hn⟩

/-- **Base case (under standard Lean axioms) (dimension `2` over `ℚ`):** on the abelian surface
`E.prod E` over `ℚ`,
where `E` is the elliptic curve $Y^2 = X^3 - X$, multiplication by every nonzero integer `n ≠ 0`
is an isogeny of degree `n.natAbs ^ (2 * 2)` without invoking `isIsogeny_and_degree_mulBy`. -/
theorem exists_dim_two_isIsogeny_and_degree_mulBy :
    ∃ A : AbelianVariety ℚ,
      A.dim = 2 ∧
      Module.finrank ℚ A.TangentSpace = 2 ∧
      ∀ n : ℤ, n ≠ 0 →
        IsIsogeny (mulBy A n) ∧ degree (mulBy A n) = n.natAbs ^ (2 * 2) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
  have hdim : (E.prod E).dim = 2 := @WeierstrassCurve.dim_prod_toAbelianVariety ℚ _ W hW W hW
  have hfin : Module.finrank ℚ (E.prod E).TangentSpace = 2 := by
    have h' : (Module.finrank ℚ (E.prod E).TangentSpace : WithBot ℕ∞) = 2 := by
      rw [finrank_tangentSpace_eq_dim, hdim]
    exact_mod_cast h'
  refine ⟨E.prod E, hdim, hfin, fun n hn ↦ ?_⟩
  have hE : IsIsogeny (mulBy E n) := @isIsogeny_mulBy_toAbelianVariety ℚ _ W hW n hn
  have hdegE : degree (mulBy E n) = n.natAbs ^ 2 := @degree_mulBy_toAbelianVariety ℚ _ W hW n hn
  obtain ⟨hisog, hdeg⟩ := isIsogeny_and_degree_mulBy_prod hE hE
  refine ⟨hisog, ?_⟩
  rw [hdeg, hdegE, ← pow_add]

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample (dropping `n ≠ 0`):** for
every
positive-dimensional abelian variety `A` (`A.dim ≠ 0`) over any field `K`, multiplication by `0`
is not an isogeny. -/
theorem not_isIsogeny_mulBy_zero_of_dim_ne_zero {K : Type u} [Field K]
    {A : AbelianVariety K} (hA : A.dim ≠ 0) :
    ¬ IsIsogeny (mulBy A 0) :=
  mt (isIsogeny_mulBy_zero_iff A).mp hA

/-- **standard Lean axioms `2`-torsion count for the non-proper multiplicative torus
$\mathbb{G}_m$ over `ℚ`:**
the `2`-torsion `{u : ℚˣ // u ^ 2 = 1}` equals `{-1, 1}` and has cardinality `2`. -/
theorem natCard_units_sq_eq_one : Nat.card {u : ℚˣ // u ^ 2 = 1} = 2 := by
  have hne : (-1 : ℚˣ) ≠ 1 := by
    intro h
    have hq : (-1 : ℚ) = 1 := congrArg Units.val h
    norm_num at hq
  let e : {u : ℚˣ // u ^ 2 = 1} ≃ Bool :=
    { toFun := fun u ↦ decide (u.1 = 1)
      invFun := fun b ↦
        if b then ⟨1, one_pow 2⟩ else ⟨-1, by ext; norm_num⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        have hval : (u : ℚ) ^ 2 = 1 := by simpa using congrArg Units.val hu
        have hfac : ((u : ℚ) - 1) * ((u : ℚ) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | hm1
        · have hu1 : u = 1 := Units.ext (sub_eq_zero.mp h1)
          subst hu1
          simp
        · have hum1 : u = -1 := Units.ext (eq_neg_of_add_eq_zero_left hm1)
          subst hum1
          simp [hne]
      right_inv := fun b ↦ by
        cases b
        · simp [hne]
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample (dropping properness):** for
the `1`-dimensional
non-proper algebraic group $\mathbb{G}_m$ over `ℚ`, the `2`-torsion `{u : ℚˣ // u ^ 2 = 1}` has
cardinality `2 ≠ 2 ^ 2 = 4`, showing that the `2g` exponent in `degree (mulBy A n) = |n|^{2g}`
requires properness. -/
theorem natCard_units_sq_eq_one_ne_four : Nat.card {u : ℚˣ // u ^ 2 = 1} ≠ 4 := by
  rw [natCard_units_sq_eq_one]
  decide

end BaseCasesAndSharpness

end

end PaperLib.AlgebraicGeometry.AbelianVariety
