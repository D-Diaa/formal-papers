module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.Positivity

/-!
# Mumford–Takemoto Slope Stability in Abelian Categories

Mumford–Takemoto slope stability in an abelian category `𝒞` equipped with short-exact additive
rank and degree invariants `(rk, deg)`:

- Short-exact additive invariants (`CategoryTheory.IsShortExactAdditive`), isomorphism invariance,
  finite biproduct additivity (`CategoryTheory.IsShortExactAdditive.map_biproduct`), and
  kernel–image additivity (`CategoryTheory.IsShortExactAdditive.map_kernel_add_image`).
- Rank-torsion-free objects (`CategoryTheory.IsRankTorsionFree`), subobject inheritance, rank-zero
  characterization, extension closure (`CategoryTheory.IsRankTorsionFree.of_shortExact`), and
  finite biproduct closure (`CategoryTheory.IsRankTorsionFree.biproduct`).
- Mumford–Takemoto slope (`CategoryTheory.mumfordSlope`), slope stability predicates
  (`CategoryTheory.IsSlopeSemistable`, `CategoryTheory.IsSlopeStable`,
  `CategoryTheory.IsSlopePolystable`), convex-combination formula, see-saw equivalences (`<`, `=`,
  `>`), and subobject monotonicity (`CategoryTheory.IsSlopeSemistable.mumfordSlope_le_of_mono`).
- Morphism vanishing (`CategoryTheory.eq_zero_of_isSlopeSemistable_of_mumfordSlope_lt`), Schur
  rigidity (`CategoryTheory.IsSlopeStable.mono_and_rk_eq_and_deg_cokernel_eq_zero`,
  `CategoryTheory.IsSlopeStable.isIso_of_mumfordSlope_eq`), extension closure, the hierarchy
  `IsSlopeStable → IsSlopePolystable → IsSlopeSemistable`, and `[Nontrivial]` witnesses on
  `Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ`.

## Main declarations

- `CategoryTheory.IsShortExactAdditive`, `CategoryTheory.IsRankTorsionFree`,
  `CategoryTheory.mumfordSlope`, `CategoryTheory.IsSlopeSemistable`,
  `CategoryTheory.IsSlopeStable`, `CategoryTheory.IsSlopePolystable`.
- `CategoryTheory.mumfordSlope_shortExact_eq_convex_comb`,
  `CategoryTheory.IsSlopeSemistable.mumfordSlope_le_of_mono`,
  `CategoryTheory.eq_zero_of_isSlopeSemistable_of_mumfordSlope_lt`,
  `CategoryTheory.IsSlopeStable.mono_and_rk_eq_and_deg_cokernel_eq_zero`,
  `CategoryTheory.IsSlopeStable.isIso_of_mumfordSlope_eq`,
  `CategoryTheory.isSlopeStable_of_rk_eq_one`, `CategoryTheory.IsSlopeStable.isSlopePolystable`,
  `CategoryTheory.isSlopePolystable_biproduct_of_isSlopeStable`,
  `CategoryTheory.isSlopeSemistable_of_shortExact`,
  `CategoryTheory.IsSlopePolystable.isSlopeSemistable`.
- `CategoryTheory.quiverTwoRk`, `CategoryTheory.quiverTwoDeg`,
  `CategoryTheory.quiverTwoStableWitness`, `CategoryTheory.quiverTwoPolystableWitness`,
  `CategoryTheory.quiverTwoUnstableWitness`.
-/
@[expose] public section

universe v u

namespace CategoryTheory

open Category Limits ZeroObject Preadditive

attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

section Defs

variable {𝒞 : Type u} [Category.{v} 𝒞] [HasZeroMorphisms 𝒞]

/-- A function $f : \mathrm{Ob}(\mathcal{C}) \to A$ into a commutative additive monoid $A$ is
short-exact additive if it vanishes on zero objects and satisfies $f(X_2) = f(X_1) + f(X_3)$ on
every short exact sequence $0 \to X_1 \to X_2 \to X_3 \to 0$. -/
class IsShortExactAdditive {A : Type*} [AddCommMonoid A] (f : 𝒞 → A) : Prop where
  /-- Every zero object has invariant value $0$. -/
  map_zero (Z : 𝒞) : Limits.IsZero Z → f Z = 0
  /-- Additivity on short exact sequences $0 \to X_1 \to X_2 \to X_3 \to 0$. -/
  map_shortExact {S : ShortComplex 𝒞} : S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃

/-- Characterization of `CategoryTheory.IsShortExactAdditive` by zero-object vanishing and
short-exact additivity. -/
theorem isShortExactAdditive_iff {A : Type*} [AddCommMonoid A] {f : 𝒞 → A} :
    IsShortExactAdditive f ↔ (∀ Z : 𝒞, Limits.IsZero Z → f Z = 0) ∧
      ∀ ⦃S : ShortComplex 𝒞⦄, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃ :=
  ⟨fun h ↦ ⟨h.map_zero, fun _ hS ↦ h.map_shortExact hS⟩, fun h ↦ ⟨h.1, fun hS ↦ h.2 hS⟩⟩

/-- Value of a short-exact additive invariant on the chosen zero object `0 : 𝒞`. -/
theorem IsShortExactAdditive.map_zero_obj [HasZeroObject 𝒞] {A : Type*} [AddCommMonoid A]
    (f : 𝒞 → A) [IsShortExactAdditive f] : f (0 : 𝒞) = 0 :=
  IsShortExactAdditive.map_zero (f := f) (0 : 𝒞) (isZero_zero 𝒞)

/-- Pointwise sum of two short-exact additive invariants into a commutative additive monoid. -/
theorem IsShortExactAdditive.add {A : Type*} [AddCommMonoid A] {f g : 𝒞 → A}
    (hf : IsShortExactAdditive f) (hg : IsShortExactAdditive g) :
    IsShortExactAdditive (fun X ↦ f X + g X) where
  map_zero Z hZ := (congrArg₂ (· + ·) (hf.1 Z hZ) (hg.1 Z hZ)).trans (add_zero 0)
  map_shortExact hS := by rw [hf.map_shortExact hS, hg.map_shortExact hS]; exact add_add_add_comm ..

/-- Postcomposition of a short-exact additive invariant with an additive monoid homomorphism. -/
theorem IsShortExactAdditive.comp_addMonoidHom {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {f : 𝒞 → A} (hf : IsShortExactAdditive f) (φ : A →+ B) :
    IsShortExactAdditive (fun X ↦ φ (f X)) where
  map_zero Z hZ := (congrArg φ (hf.1 Z hZ)).trans φ.map_zero
  map_shortExact hS := by rw [hf.map_shortExact hS, map_add]

end Defs

section RankTorsionFreeDef

variable {𝒞 : Type u} [Category.{v} 𝒞]

/-- An object $E \in \mathrm{Ob}(\mathcal{C})$ is `rk`-torsion-free if every monomorphism
$\iota : F \hookrightarrow E$ with $\mathrm{rk}(F) = 0$ has $F$ a zero object. -/
def IsRankTorsionFree (rk : 𝒞 → ℕ) (E : 𝒞) : Prop :=
  ∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → rk F = 0 → Limits.IsZero F

/-- Definitional equality for `CategoryTheory.IsRankTorsionFree`. -/
theorem isRankTorsionFree_def (rk : 𝒞 → ℕ) (E : 𝒞) :
    IsRankTorsionFree rk E = (∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → rk F = 0 → Limits.IsZero F) := rfl

/-- Unfolding characterization of `CategoryTheory.IsRankTorsionFree`. -/
@[simp, grind =] theorem isRankTorsionFree_iff {rk : 𝒞 → ℕ} {E : 𝒞} :
    IsRankTorsionFree rk E ↔ ∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → rk F = 0 → Limits.IsZero F := Iff.rfl

/-- Elimination helper for `CategoryTheory.IsRankTorsionFree` using `[Mono ι]`. -/
theorem IsRankTorsionFree.isZero_of_mono {rk : 𝒞 → ℕ} {E F : 𝒞} (hE : IsRankTorsionFree rk E)
    (ι : F ⟶ E) [Mono ι] (hF : rk F = 0) : Limits.IsZero F := hE ι inferInstance hF

/-- Every subobject $F \hookrightarrow E$ of an `rk`-torsion-free object is `rk`-torsion-free. -/
theorem IsRankTorsionFree.of_mono {rk : 𝒞 → ℕ} {E F : 𝒞} (hE : IsRankTorsionFree rk E)
    (ι : F ⟶ E) [Mono ι] : IsRankTorsionFree rk F :=
  fun _ j hj hH ↦ have : Mono j := hj; hE (j ≫ ι) (mono_comp j ι) hH

/-- Invariance of `CategoryTheory.IsRankTorsionFree` under isomorphism. -/
theorem isRankTorsionFree_iff_of_iso {rk : 𝒞 → ℕ} {E₁ E₂ : 𝒞} (e : E₁ ≅ E₂) :
    IsRankTorsionFree rk E₁ ↔ IsRankTorsionFree rk E₂ :=
  ⟨fun h ↦ h.of_mono e.inv, fun h ↦ h.of_mono e.hom⟩

end RankTorsionFreeDef

section AbelianClosure

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]

private noncomputable abbrev kernelImageShortComplex {X Y : 𝒞} (ψ : X ⟶ Y) : ShortComplex 𝒞 :=
  ShortComplex.mk (kernel.ι ψ) (Limits.factorThruImage ψ) (by
    rw [← cancel_mono (Limits.image.ι ψ), assoc, Limits.image.fac, kernel.condition, zero_comp])

private lemma kernelImageShortComplex_shortExact {X Y : 𝒞} (ψ : X ⟶ Y) :
    (kernelImageShortComplex ψ).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun k hk ↦ kernel.lift ψ k (by
      rw [← Limits.image.fac ψ, ← assoc, (hk : k ≫ Limits.factorThruImage ψ = 0), zero_comp]))
    (fun _ _ ↦ kernel.lift_ι _ _ _)
    (fun _ _ _ hm ↦ equalizer.hom_ext (by simpa only [kernel.lift_ι] using hm))))
    (inferInstanceAs (Mono (kernel.ι ψ))) (inferInstanceAs (Epi (Limits.factorThruImage ψ)))

private lemma cokernelSequence_shortExact {F E : 𝒞} (ι : F ⟶ E) [Mono ι] :
    (ShortComplex.cokernelSequence ι).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact ι)
    (inferInstanceAs (Mono ι)) inferInstance

private noncomputable abbrev biproductSplitOffShortComplex {J : Type} [Fintype J] (G : J → 𝒞)
    (i : J) : ShortComplex 𝒞 :=
  ShortComplex.mk (biproduct.fromSubtype G fun j ↦ j ≠ i) (biproduct.π G i)
    (by classical exact biproduct.hom_ext' _ _ fun ⟨j, hj⟩ ↦ by simp)

private noncomputable def biproductSplitOffSplitting {J : Type} [Fintype J] (G : J → 𝒞) (i : J) :
    (biproductSplitOffShortComplex G i).Splitting := by
  classical
  refine { r := biproduct.toSubtype G fun j ↦ j ≠ i
           s := biproduct.ι G i, f_r := biproduct.fromSubtype_toSubtype G _
           s_g := biproduct.ι_π_self G i, id := ?_ }
  refine biproduct.hom_ext' _ _ fun j ↦ ?_
  dsimp [biproductSplitOffShortComplex]; simp only [Preadditive.comp_add, Category.comp_id]
  by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

private lemma biproductSplitOff_shortExact {J : Type} [Fintype J] (G : J → 𝒞) (i : J) :
    (biproductSplitOffShortComplex G i).ShortExact := (biproductSplitOffSplitting G i).shortExact

private lemma isZero_biproduct_of_isEmpty {J : Type} [IsEmpty J] (G : J → 𝒞) :
    Limits.IsZero (⨁ G) := by
  rw [Limits.IsZero.iff_id_eq_zero]; exact biproduct.hom_ext' _ _ fun j ↦ isEmptyElim j

private lemma card_subtype_ne {K : Type} [Fintype K] [DecidableEq K] (i : K) :
    Fintype.card {j : K // j ≠ i} = Fintype.card K - 1 := by
  have := Fintype.card_subtype_compl (fun j : K ↦ j = i)
  have : Fintype.card {j : K // j = i} = 1 := Fintype.card_unique
  change Fintype.card {j : K // ¬ j = i} = _; omega

section InvariantProperties

variable {A : Type*} [AddCommMonoid A] (f : 𝒞 → A) [IsShortExactAdditive f]

/-- Every short-exact additive invariant is invariant under isomorphism: $X \cong Y \implies
f(X) = f(Y)$. -/
theorem IsShortExactAdditive.map_iso {X Y : 𝒞} (e : X ≅ Y) : f X = f Y := by
  let S : ShortComplex 𝒞 := ShortComplex.mk e.hom (0 : Y ⟶ (0 : 𝒞)) comp_zero
  have hsplit : S.Splitting := ShortComplex.Splitting.ofIsIsoOfIsZero S
    (by dsimp [S]; infer_instance) (by dsimp [S]; exact isZero_zero 𝒞)
  have h := IsShortExactAdditive.map_shortExact (f := f) hsplit.shortExact
  dsimp [S] at h; rw [IsShortExactAdditive.map_zero_obj f, add_zero] at h; exact h.symm

/-- Isomorphism invariance of a short-exact additive invariant along `[IsIso φ]`. -/
theorem IsShortExactAdditive.map_of_isIso {X Y : 𝒞} (φ : X ⟶ Y) [IsIso φ] : f X = f Y :=
  IsShortExactAdditive.map_iso f (asIso φ)

/-- Additivity of a short-exact additive invariant on binary biproducts. -/
theorem IsShortExactAdditive.map_biprod (X₁ X₂ : 𝒞) : f (X₁ ⊞ X₂) = f X₁ + f X₂ :=
  IsShortExactAdditive.map_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X₁ X₂).shortExact

/-- Additivity of a short-exact additive invariant on arbitrary finite biproducts
$f(\bigoplus_{i \in J} G_i) = \sum_{i \in J} f(G_i)$. -/
theorem IsShortExactAdditive.map_biproduct {J : Type} [Fintype J] (G : J → 𝒞) :
    f (⨁ G) = ∑ i : J, f (G i) := by
  classical
  suffices ∀ n : ℕ, ∀ {K : Type} [Fintype K] (H : K → 𝒞), Fintype.card K = n →
      f (⨁ H) = ∑ k : K, f (H k) from this (Fintype.card J) G rfl
  intro n; induction n with
  | zero =>
    intro K _ H hcard; have : IsEmpty K := Fintype.card_eq_zero_iff.mp hcard
    rw [IsShortExactAdditive.map_zero (f := f) (⨁ H) (isZero_biproduct_of_isEmpty H),
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    intro K _ H hcard; classical
    obtain ⟨i⟩ : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    have hse := IsShortExactAdditive.map_shortExact (f := f) (biproductSplitOff_shortExact H i)
    dsimp [biproductSplitOffShortComplex] at hse
    have hcard' : Fintype.card {j : K // j ≠ i} = n := by have := card_subtype_ne i; omega
    rw [hse, ih (Subtype.restrict (fun j ↦ j ≠ i) H) hcard']
    have : Subsingleton {x : K // ¬ x ≠ i} :=
      ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext ((not_not.mp hx).trans (not_not.mp hy).symm)⟩
    rw [← Fintype.sum_subsingleton (fun j : {x : K // ¬ x ≠ i} ↦ f (H j.1)) ⟨i, not_not.mpr rfl⟩]
    exact Fintype.sum_subtype_add_sum_subtype (fun j : K ↦ j ≠ i) (fun j ↦ f (H j))

/-- Additivity of a short-exact additive invariant on `Fin m`-indexed finite biproducts. -/
theorem IsShortExactAdditive.map_biproduct_fin {m : ℕ} (G : Fin m → 𝒞) :
    f (⨁ G) = ∑ i : Fin m, f (G i) := IsShortExactAdditive.map_biproduct f G

/-- Kernel–image additivity: $f(X) = f(\ker\psi) + f(\mathrm{im}\,\psi)$. -/
theorem IsShortExactAdditive.map_kernel_add_image {X Y : 𝒞} (ψ : X ⟶ Y) :
    f X = f (Limits.kernel ψ) + f (Limits.image ψ) :=
  IsShortExactAdditive.map_shortExact (kernelImageShortComplex_shortExact ψ)

/-- Kernel–abelian-image additivity: $f(X) = f(\ker\psi) + f(\mathrm{Abelian.image}\,\psi)$. -/
theorem IsShortExactAdditive.map_kernel_add_abelianImage {X Y : 𝒞} (ψ : X ⟶ Y) :
    f X = f (Limits.kernel ψ) + f (Abelian.image ψ) := by
  rw [IsShortExactAdditive.map_kernel_add_image f ψ,
    IsShortExactAdditive.map_iso f (Abelian.imageIsoImage ψ).symm]

/-- Additivity along a monomorphism $\iota : F \hookrightarrow E$ and its cokernel. -/
theorem IsShortExactAdditive.map_mono_add_cokernel {F E : 𝒞} (ι : F ⟶ E) [Mono ι] :
    f E = f F + f (Limits.cokernel ι) :=
  IsShortExactAdditive.map_shortExact (cokernelSequence_shortExact ι)

end InvariantProperties

section RankTorsionFreeClosure

variable {rk : 𝒞 → ℕ}

/-- Every zero object in an abelian category is `rk`-torsion-free. -/
theorem IsRankTorsionFree.of_isZero {Z : 𝒞} (hZ : Limits.IsZero Z) : IsRankTorsionFree rk Z := by
  intro F ι hι _; have : Mono ι := hι
  rw [Limits.IsZero.iff_id_eq_zero]
  exact (cancel_mono ι).mp (by rw [id_comp, zero_comp]; exact hZ.eq_of_tgt _ _)

variable [IsShortExactAdditive rk]

/-- An `rk`-torsion-free object has rank zero if and only if it is a zero object. -/
theorem IsRankTorsionFree.rk_eq_zero_iff_isZero {E : 𝒞} (hE : IsRankTorsionFree rk E) :
    rk E = 0 ↔ Limits.IsZero E :=
  ⟨fun h0 ↦ hE.isZero_of_mono (𝟙 E) h0, fun hZ ↦ IsShortExactAdditive.map_zero (f := rk) E hZ⟩

/-- An `rk`-torsion-free object is not a zero object if and only if its rank is positive. -/
theorem IsRankTorsionFree.rk_pos_iff_not_isZero {E : 𝒞} (hE : IsRankTorsionFree rk E) :
    0 < rk E ↔ ¬ Limits.IsZero E := by rw [← hE.rk_eq_zero_iff_isZero]; omega

/-- Extension closure of `CategoryTheory.IsRankTorsionFree` on short exact sequences. -/
theorem IsRankTorsionFree.of_shortExact {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : IsRankTorsionFree rk S.X₁) (h₃ : IsRankTorsionFree rk S.X₃) :
    IsRankTorsionFree rk S.X₂ := by
  have := hS.mono_f
  intro F ι hι hF; have : Mono ι := hι
  let g : F ⟶ S.X₃ := ι ≫ S.g
  have hrkF := IsShortExactAdditive.map_kernel_add_image rk g
  have hzero_im : Limits.IsZero (Limits.image g) :=
    h₃.isZero_of_mono (Limits.image.ι g) (by omega)
  have hg : ι ≫ S.g = 0 := by
    change g = 0
    rw [← Limits.image.fac g, hzero_im.eq_of_tgt (Limits.factorThruImage g) 0, zero_comp]
  exact h₁ (hS.exact.lift ι hg) (mono_of_mono_fac (hS.exact.lift_f ι hg)) hF

/-- Binary biproduct closure of `CategoryTheory.IsRankTorsionFree`. -/
theorem IsRankTorsionFree.biprod {E₁ E₂ : 𝒞} (h₁ : IsRankTorsionFree rk E₁)
    (h₂ : IsRankTorsionFree rk E₂) : IsRankTorsionFree rk (E₁ ⊞ E₂) :=
  IsRankTorsionFree.of_shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct E₁ E₂).shortExact h₁ h₂

/-- Finite biproduct closure of `CategoryTheory.IsRankTorsionFree` over any finite index type. -/
theorem IsRankTorsionFree.biproduct {J : Type} [Finite J] {G : J → 𝒞}
    (hG : ∀ i : J, IsRankTorsionFree rk (G i)) : IsRankTorsionFree rk (⨁ G) := by
  classical
  let _ := Fintype.ofFinite J
  suffices ∀ n : ℕ, ∀ {K : Type} [Fintype K] {H : K → 𝒞}, Fintype.card K = n →
      (∀ k : K, IsRankTorsionFree rk (H k)) → IsRankTorsionFree rk (⨁ H) from
    this (Fintype.card J) rfl hG
  intro n; induction n with
  | zero =>
    intro K _ H hcard _; have : IsEmpty K := Fintype.card_eq_zero_iff.mp hcard
    exact IsRankTorsionFree.of_isZero (isZero_biproduct_of_isEmpty H)
  | succ n ih =>
    intro K _ H hcard hH; classical
    obtain ⟨i⟩ : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    have hcard' : Fintype.card {j : K // j ≠ i} = n := by have := card_subtype_ne i; omega
    exact IsRankTorsionFree.of_shortExact (biproductSplitOff_shortExact H i)
      (ih hcard' fun j ↦ hH j.1) (hH i)

/-- `Fin m`-indexed finite biproduct closure of `CategoryTheory.IsRankTorsionFree`. -/
theorem IsRankTorsionFree.biproduct_fin {m : ℕ} {G : Fin m → 𝒞}
    (hG : ∀ i : Fin m, IsRankTorsionFree rk (G i)) : IsRankTorsionFree rk (⨁ G) :=
  IsRankTorsionFree.biproduct hG

end RankTorsionFreeClosure
end AbelianClosure

section SlopeFormula

variable {𝒞 : Type u}

/-- The Mumford–Takemoto slope $\mu(E) = \deg(E) / \mathrm{rk}(E) \in \mathbb{R}$ of an object $E$
with positive rank $\mathrm{rk}(E) \ge 1$. -/
noncomputable def mumfordSlope (rk : 𝒞 → ℕ) (deg : 𝒞 → ℝ) (E : 𝒞) : ℝ := deg E / (rk E : ℝ)

/-- Definitional formula for `CategoryTheory.mumfordSlope`. -/
theorem mumfordSlope_def (rk : 𝒞 → ℕ) (deg : 𝒞 → ℝ) (E : 𝒞) :
    mumfordSlope rk deg E = deg E / (rk E : ℝ) := rfl

/-- Clearing the positive rank denominator: $\mathrm{rk}(E)\,\mu(E) = \deg(E)$ when
$\mathrm{rk}(E) > 0$. -/
theorem rk_mul_mumfordSlope {rk : 𝒞 → ℕ} {deg : 𝒞 → ℝ} {E : 𝒞} (hpos : 0 < rk E) :
    (rk E : ℝ) * mumfordSlope rk deg E = deg E :=
  mul_div_cancel₀ (deg E) (Nat.cast_ne_zero.mpr hpos.ne')

end SlopeFormula

section SemistableAndStableDefs

variable {𝒞 : Type u} [Category.{v} 𝒞]

/-- An object $E$ is Mumford–Takemoto slope semistable if $E$ is `rk`-torsion-free, has positive
rank, and satisfies $\mu(F) \le \mu(E)$ for every subobject $\iota : F \hookrightarrow E$ with
$0 < \mathrm{rk}(F) < \mathrm{rk}(E)$. -/
def IsSlopeSemistable (rk : 𝒞 → ℕ) (deg : 𝒞 → ℝ) (E : 𝒞) : Prop :=
  IsRankTorsionFree rk E ∧ 0 < rk E ∧
    ∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → 0 < rk F → rk F < rk E →
      mumfordSlope rk deg F ≤ mumfordSlope rk deg E

/-- Definitional equality for `CategoryTheory.IsSlopeSemistable`. -/
theorem isSlopeSemistable_def (rk : 𝒞 → ℕ) (deg : 𝒞 → ℝ) (E : 𝒞) :
    IsSlopeSemistable rk deg E = (IsRankTorsionFree rk E ∧ 0 < rk E ∧
      ∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → 0 < rk F → rk F < rk E →
        mumfordSlope rk deg F ≤ mumfordSlope rk deg E) := rfl

/-- Unfolding characterization of `CategoryTheory.IsSlopeSemistable`. -/
@[simp, grind =] theorem isSlopeSemistable_iff {rk : 𝒞 → ℕ} {deg : 𝒞 → ℝ} {E : 𝒞} :
    IsSlopeSemistable rk deg E ↔ IsRankTorsionFree rk E ∧ 0 < rk E ∧
      ∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → 0 < rk F → rk F < rk E →
        mumfordSlope rk deg F ≤ mumfordSlope rk deg E := Iff.rfl

/-- An object $E$ is Mumford–Takemoto slope stable if $E$ is `rk`-torsion-free, has positive rank,
and satisfies $\mu(F) < \mu(E)$ for every subobject $\iota : F \hookrightarrow E$ with
$0 < \mathrm{rk}(F) < \mathrm{rk}(E)$. -/
def IsSlopeStable (rk : 𝒞 → ℕ) (deg : 𝒞 → ℝ) (E : 𝒞) : Prop :=
  IsRankTorsionFree rk E ∧ 0 < rk E ∧
    ∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → 0 < rk F → rk F < rk E →
      mumfordSlope rk deg F < mumfordSlope rk deg E

/-- Definitional equality for `CategoryTheory.IsSlopeStable`. -/
theorem isSlopeStable_def (rk : 𝒞 → ℕ) (deg : 𝒞 → ℝ) (E : 𝒞) :
    IsSlopeStable rk deg E = (IsRankTorsionFree rk E ∧ 0 < rk E ∧
      ∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → 0 < rk F → rk F < rk E →
        mumfordSlope rk deg F < mumfordSlope rk deg E) := rfl

/-- Unfolding characterization of `CategoryTheory.IsSlopeStable`. -/
@[simp, grind =] theorem isSlopeStable_iff {rk : 𝒞 → ℕ} {deg : 𝒞 → ℝ} {E : 𝒞} :
    IsSlopeStable rk deg E ↔ IsRankTorsionFree rk E ∧ 0 < rk E ∧
      ∀ ⦃F : 𝒞⦄ (ι : F ⟶ E), Mono ι → 0 < rk F → rk F < rk E →
        mumfordSlope rk deg F < mumfordSlope rk deg E := Iff.rfl

/-- Every slope-stable object is immediately slope semistable. -/
theorem IsSlopeStable.isSlopeSemistable {rk : 𝒞 → ℕ} {deg : 𝒞 → ℝ} {E : 𝒞}
    (hE : IsSlopeStable rk deg E) : IsSlopeSemistable rk deg E :=
  ⟨hE.1, hE.2.1, fun _ ι hι hpos hlt ↦ le_of_lt (hE.2.2 ι hι hpos hlt)⟩

/-- Every `rk`-torsion-free object $L$ of rank $\mathrm{rk}(L) = 1$ is slope stable. -/
theorem isSlopeStable_of_rk_eq_one {rk : 𝒞 → ℕ} (deg : 𝒞 → ℝ) {L : 𝒞}
    (htf : IsRankTorsionFree rk L) (hrk : rk L = 1) : IsSlopeStable rk deg L :=
  ⟨htf, by omega, fun _ _ _ hpos hlt ↦ by omega⟩

end SemistableAndStableDefs

section PolystableAndAbelianTheory

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]

/-- An object $E$ is Mumford–Takemoto slope polystable if $E$ is `rk`-torsion-free of positive rank
and is isomorphic to a nonempty finite biproduct $\bigoplus_{i=1}^m G_i$ ($m \ge 1$) of
slope-stable objects of slope equal to $\mu(E)$. -/
def IsSlopePolystable (rk : 𝒞 → ℕ) (deg : 𝒞 → ℝ) (E : 𝒞) : Prop :=
  IsRankTorsionFree rk E ∧ 0 < rk E ∧
    ∃ m : ℕ, 0 < m ∧ ∃ G : Fin m → 𝒞,
      (∀ i : Fin m,
        IsSlopeStable rk deg (G i) ∧ mumfordSlope rk deg (G i) = mumfordSlope rk deg E) ∧
        Nonempty (E ≅ ⨁ G)

/-- Definitional equality for `CategoryTheory.IsSlopePolystable`. -/
theorem isSlopePolystable_def (rk : 𝒞 → ℕ) (deg : 𝒞 → ℝ) (E : 𝒞) :
    IsSlopePolystable rk deg E = (IsRankTorsionFree rk E ∧ 0 < rk E ∧
      ∃ m : ℕ, 0 < m ∧ ∃ G : Fin m → 𝒞, (∀ i : Fin m,
        IsSlopeStable rk deg (G i) ∧ mumfordSlope rk deg (G i) = mumfordSlope rk deg E) ∧
        Nonempty (E ≅ ⨁ G)) := rfl

/-- Unfolding characterization of `CategoryTheory.IsSlopePolystable`. -/
@[simp, grind =] theorem isSlopePolystable_iff {rk : 𝒞 → ℕ} {deg : 𝒞 → ℝ} {E : 𝒞} :
    IsSlopePolystable rk deg E ↔ IsRankTorsionFree rk E ∧ 0 < rk E ∧
      ∃ m : ℕ, 0 < m ∧ ∃ G : Fin m → 𝒞, (∀ i : Fin m,
        IsSlopeStable rk deg (G i) ∧ mumfordSlope rk deg (G i) = mumfordSlope rk deg E) ∧
        Nonempty (E ≅ ⨁ G) := Iff.rfl

/-- Every slope-stable object $E$ is slope polystable via the singleton biproduct. -/
theorem IsSlopeStable.isSlopePolystable {rk : 𝒞 → ℕ} {deg : 𝒞 → ℝ} {E : 𝒞}
    (hE : IsSlopeStable rk deg E) : IsSlopePolystable rk deg E := by
  let G : Fin 1 → 𝒞 := fun _ ↦ E
  let isoSingle : E ≅ ⨁ G :=
    { hom := biproduct.lift fun _ ↦ 𝟙 E, inv := biproduct.π G 0,
      hom_inv_id := biproduct.lift_π _ _,
      inv_hom_id := biproduct.hom_ext _ _ fun j ↦ by
        rw [Fin.eq_zero j, assoc, biproduct.lift_π, comp_id, id_comp] }
  exact ⟨hE.1, hE.2.1, 1, Nat.one_pos, G, fun _ ↦ ⟨hE, rfl⟩, ⟨isoSingle⟩⟩

section ConvexCombFormula

variable {rk : 𝒞 → ℕ} {deg : 𝒞 → ℝ} [IsShortExactAdditive deg]

/-- **Mumford–Takemoto convex-combination formula** on short exact sequences with
$\mathrm{rk}(X_1), \mathrm{rk}(X_3) \ge 1$. -/
theorem mumfordSlope_shortExact_eq_convex_comb {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₂ =
      ((rk S.X₁ : ℝ) / (rk S.X₂ : ℝ)) * mumfordSlope rk deg S.X₁ +
        ((rk S.X₃ : ℝ) / (rk S.X₂ : ℝ)) * mumfordSlope rk deg S.X₃ := by
  have hdeg : deg S.X₂ = deg S.X₁ + deg S.X₃ := IsShortExactAdditive.map_shortExact hS
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, rk_mul_mumfordSlope (deg := deg) h₁,
    rk_mul_mumfordSlope (deg := deg) h₃, ← add_div, ← hdeg, mumfordSlope_def]

end ConvexCombFormula

section SeeSawAndMonotonicity

variable {rk : 𝒞 → ℕ} {deg : 𝒞 → ℝ} [IsShortExactAdditive rk] [IsShortExactAdditive deg]

/-- Isomorphism invariance of positive rank and Mumford–Takemoto slope. -/
theorem mumfordSlope_eq_of_iso {E₁ E₂ : 𝒞} (e : E₁ ≅ E₂) (hpos : 0 < rk E₁) :
    0 < rk E₂ ∧ mumfordSlope rk deg E₁ = mumfordSlope rk deg E₂ := by
  have hrk := IsShortExactAdditive.map_iso rk e
  have hdeg := IsShortExactAdditive.map_iso deg e
  exact ⟨hrk ▸ hpos, by rw [mumfordSlope_def, mumfordSlope_def, hrk, hdeg]⟩

/-- Isomorphism invariance of `CategoryTheory.IsSlopeSemistable`. -/
theorem isSlopeSemistable_iff_of_iso {E₁ E₂ : 𝒞} (e : E₁ ≅ E₂) :
    IsSlopeSemistable rk deg E₁ ↔ IsSlopeSemistable rk deg E₂ := by
  have transfer : ∀ {A B : 𝒞} (φ : A ≅ B),
      IsSlopeSemistable rk deg A → IsSlopeSemistable rk deg B := fun φ ⟨htf, hpos, hsub⟩ ↦ by
    obtain ⟨hposB, hμAB⟩ := mumfordSlope_eq_of_iso (deg := deg) φ hpos
    refine ⟨(isRankTorsionFree_iff_of_iso φ).mp htf, hposB, fun F ι hι hposF hlt ↦ ?_⟩
    have : Mono ι := hι; rw [← hμAB]
    exact hsub (ι ≫ φ.inv) (mono_comp ι φ.inv) hposF (by rwa [IsShortExactAdditive.map_iso rk φ])
  exact ⟨transfer e, transfer e.symm⟩

/-- Isomorphism invariance of `CategoryTheory.IsSlopeStable`. -/
theorem isSlopeStable_iff_of_iso {E₁ E₂ : 𝒞} (e : E₁ ≅ E₂) :
    IsSlopeStable rk deg E₁ ↔ IsSlopeStable rk deg E₂ := by
  have transfer : ∀ {A B : 𝒞} (φ : A ≅ B),
      IsSlopeStable rk deg A → IsSlopeStable rk deg B := fun φ ⟨htf, hpos, hsub⟩ ↦ by
    obtain ⟨hposB, hμAB⟩ := mumfordSlope_eq_of_iso (deg := deg) φ hpos
    refine ⟨(isRankTorsionFree_iff_of_iso φ).mp htf, hposB, fun F ι hι hposF hlt ↦ ?_⟩
    have : Mono ι := hι; rw [← hμAB]
    exact hsub (ι ≫ φ.inv) (mono_comp ι φ.inv) hposF (by rwa [IsShortExactAdditive.map_iso rk φ])
  exact ⟨transfer e, transfer e.symm⟩

/-- In a short exact sequence with $\mathrm{rk}(X_1), \mathrm{rk}(X_3) \ge 1$,
$\mathrm{rk}(X_2) = \mathrm{rk}(X_1) + \mathrm{rk}(X_3) \ge 2$. -/
theorem two_le_rk_X₂_of_shortExact {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    rk S.X₂ = rk S.X₁ + rk S.X₃ ∧ 2 ≤ rk S.X₂ := by
  have hrk := IsShortExactAdditive.map_shortExact (f := rk) hS; exact ⟨hrk, by omega⟩

private lemma mumfordSlope_sub_X₁_and_X₃_sub {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₂ - mumfordSlope rk deg S.X₁ =
      ((rk S.X₃ : ℝ) / (rk S.X₂ : ℝ)) * (mumfordSlope rk deg S.X₃ - mumfordSlope rk deg S.X₁) ∧
    mumfordSlope rk deg S.X₃ - mumfordSlope rk deg S.X₂ =
      ((rk S.X₁ : ℝ) / (rk S.X₂ : ℝ)) * (mumfordSlope rk deg S.X₃ - mumfordSlope rk deg S.X₁) := by
  have hrk : (rk S.X₂ : ℝ) = (rk S.X₁ : ℝ) + (rk S.X₃ : ℝ) := by
    exact_mod_cast IsShortExactAdditive.map_shortExact (f := rk) hS
  have h₂_ne : (rk S.X₂ : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (by have := (two_le_rk_X₂_of_shortExact hS h₁ h₃).2; omega)).ne'
  rw [mumfordSlope_shortExact_eq_convex_comb hS h₁ h₃]
  exact ⟨mul_left_cancel₀ h₂_ne (by field_simp [h₂_ne]; rw [hrk]; ring),
    mul_left_cancel₀ h₂_ne (by field_simp [h₂_ne]; rw [hrk]; ring)⟩

private lemma rk_weights_pos {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    0 < (rk S.X₁ : ℝ) / (rk S.X₂ : ℝ) ∧ 0 < (rk S.X₃ : ℝ) / (rk S.X₂ : ℝ) := by
  have hrk := (two_le_rk_X₂_of_shortExact hS h₁ h₃).1
  exact ⟨div_pos (Nat.cast_pos.mpr h₁) (Nat.cast_pos.mpr (by omega)),
    div_pos (Nat.cast_pos.mpr h₃) (Nat.cast_pos.mpr (by omega))⟩

/-- **See-saw principle** (`<`, left pair): $\mu(X_1) < \mu(X_2) \iff \mu(X_1) < \mu(X_3)$. -/
theorem mumfordSlope_X₁_lt_X₂_iff {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₁ < mumfordSlope rk deg S.X₂ ↔
      mumfordSlope rk deg S.X₁ < mumfordSlope rk deg S.X₃ := by
  rw [← sub_pos, (mumfordSlope_sub_X₁_and_X₃_sub hS h₁ h₃).1,
    mul_pos_iff_of_pos_left (rk_weights_pos hS h₁ h₃).2, sub_pos]

/-- **See-saw principle** (`<`, right pair): $\mu(X_2) < \mu(X_3) \iff \mu(X_1) < \mu(X_3)$. -/
theorem mumfordSlope_X₂_lt_X₃_iff {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₂ < mumfordSlope rk deg S.X₃ ↔
      mumfordSlope rk deg S.X₁ < mumfordSlope rk deg S.X₃ := by
  rw [← sub_pos, (mumfordSlope_sub_X₁_and_X₃_sub hS h₁ h₃).2,
    mul_pos_iff_of_pos_left (rk_weights_pos hS h₁ h₃).1, sub_pos]

/-- **See-saw principle** (`<`, middle): $\mu(X_1) < \mu(X_2) \iff \mu(X_2) < \mu(X_3)$. -/
theorem mumfordSlope_X₁_lt_X₂_iff_X₂_lt_X₃ {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₁ < mumfordSlope rk deg S.X₂ ↔
      mumfordSlope rk deg S.X₂ < mumfordSlope rk deg S.X₃ :=
  (mumfordSlope_X₁_lt_X₂_iff hS h₁ h₃).trans (mumfordSlope_X₂_lt_X₃_iff hS h₁ h₃).symm

/-- **See-saw principle** (`=`, left pair): $\mu(X_1) = \mu(X_2) \iff \mu(X_1) = \mu(X_3)$. -/
theorem mumfordSlope_X₁_eq_X₂_iff {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₁ = mumfordSlope rk deg S.X₂ ↔
      mumfordSlope rk deg S.X₁ = mumfordSlope rk deg S.X₃ := by
  rw [eq_comm, ← sub_eq_zero, (mumfordSlope_sub_X₁_and_X₃_sub hS h₁ h₃).1, mul_eq_zero,
    or_iff_right (rk_weights_pos hS h₁ h₃).2.ne', sub_eq_zero, eq_comm]

/-- **See-saw principle** (`=`, right pair): $\mu(X_2) = \mu(X_3) \iff \mu(X_1) = \mu(X_3)$. -/
theorem mumfordSlope_X₂_eq_X₃_iff {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₂ = mumfordSlope rk deg S.X₃ ↔
      mumfordSlope rk deg S.X₁ = mumfordSlope rk deg S.X₃ := by
  rw [eq_comm, ← sub_eq_zero, (mumfordSlope_sub_X₁_and_X₃_sub hS h₁ h₃).2, mul_eq_zero,
    or_iff_right (rk_weights_pos hS h₁ h₃).1.ne', sub_eq_zero, eq_comm]

/-- **See-saw principle** (`=`, middle): $\mu(X_1) = \mu(X_2) \iff \mu(X_2) = \mu(X_3)$. -/
theorem mumfordSlope_X₁_eq_X₂_iff_X₂_eq_X₃ {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₁ = mumfordSlope rk deg S.X₂ ↔
      mumfordSlope rk deg S.X₂ = mumfordSlope rk deg S.X₃ :=
  (mumfordSlope_X₁_eq_X₂_iff hS h₁ h₃).trans (mumfordSlope_X₂_eq_X₃_iff hS h₁ h₃).symm

/-- **See-saw principle** (`>`, left pair): $\mu(X_2) < \mu(X_1) \iff \mu(X_3) < \mu(X_1)$. -/
theorem mumfordSlope_X₂_lt_X₁_iff {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₂ < mumfordSlope rk deg S.X₁ ↔
      mumfordSlope rk deg S.X₃ < mumfordSlope rk deg S.X₁ := by
  have hsub : mumfordSlope rk deg S.X₁ - mumfordSlope rk deg S.X₂ =
      ((rk S.X₃ : ℝ) / (rk S.X₂ : ℝ)) * (mumfordSlope rk deg S.X₁ - mumfordSlope rk deg S.X₃) := by
    linarith [(mumfordSlope_sub_X₁_and_X₃_sub (deg := deg) hS h₁ h₃).1]
  rw [← sub_pos, hsub, mul_pos_iff_of_pos_left (rk_weights_pos hS h₁ h₃).2, sub_pos]

/-- **See-saw principle** (`>`, right pair): $\mu(X_3) < \mu(X_2) \iff \mu(X_3) < \mu(X_1)$. -/
theorem mumfordSlope_X₃_lt_X₂_iff {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₃ < mumfordSlope rk deg S.X₂ ↔
      mumfordSlope rk deg S.X₃ < mumfordSlope rk deg S.X₁ := by
  have hsub : mumfordSlope rk deg S.X₂ - mumfordSlope rk deg S.X₃ =
      ((rk S.X₁ : ℝ) / (rk S.X₂ : ℝ)) * (mumfordSlope rk deg S.X₁ - mumfordSlope rk deg S.X₃) := by
    linarith [(mumfordSlope_sub_X₁_and_X₃_sub (deg := deg) hS h₁ h₃).2]
  rw [← sub_pos, hsub, mul_pos_iff_of_pos_left (rk_weights_pos hS h₁ h₃).1, sub_pos]

/-- **See-saw principle** (`>`, middle comparison):
$\mu(X_2) < \mu(X_1) \iff \mu(X_3) < \mu(X_2)$. -/
theorem mumfordSlope_X₂_lt_X₁_iff_X₃_lt_X₂ {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₂ < mumfordSlope rk deg S.X₁ ↔
      mumfordSlope rk deg S.X₃ < mumfordSlope rk deg S.X₂ :=
  (mumfordSlope_X₂_lt_X₁_iff hS h₁ h₃).trans (mumfordSlope_X₃_lt_X₂_iff hS h₁ h₃).symm

/-- **See-saw principle** (`≤`): $\mu(X_1) \le \mu(X_2) \iff \mu(X_2) \le \mu(X_3)$. -/
theorem mumfordSlope_X₁_le_X₂_iff_X₂_le_X₃ {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : 0 < rk S.X₁) (h₃ : 0 < rk S.X₃) :
    mumfordSlope rk deg S.X₁ ≤ mumfordSlope rk deg S.X₂ ↔
      mumfordSlope rk deg S.X₂ ≤ mumfordSlope rk deg S.X₃ := by
  rw [← not_lt, ← not_lt, mumfordSlope_X₂_lt_X₁_iff_X₃_lt_X₂ hS h₁ h₃]

/-- **Equal-rank subobject degree monotonicity**: under torsion degree nonnegativity, every
monomorphism $\iota : F \hookrightarrow E$ with $\mathrm{rk}(F) = \mathrm{rk}(E)$ satisfies
$\deg(F) \le \deg(E)$. -/
theorem deg_le_of_mono_of_rk_eq (htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T)
    {F E : 𝒞} (ι : F ⟶ E) [Mono ι] (hrk : rk F = rk E) : deg F ≤ deg E := by
  have hrk_coker := IsShortExactAdditive.map_mono_add_cokernel rk ι
  have hdeg_coker := htors (Limits.cokernel ι) (by omega)
  have hdeg_eq := IsShortExactAdditive.map_mono_add_cokernel deg ι
  linarith

/-- **Equal-rank subobject slope monotonicity**: under torsion degree nonnegativity, every
monomorphism $\iota : F \hookrightarrow E$ with $\mathrm{rk}(F) = \mathrm{rk}(E) \ge 1$ satisfies
$\mu(F) \le \mu(E)$. -/
theorem mumfordSlope_le_of_mono_of_rk_eq (htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T)
    {F E : 𝒞} (ι : F ⟶ E) [Mono ι] (hpos : 0 < rk F) (hrk : rk F = rk E) :
    mumfordSlope rk deg F ≤ mumfordSlope rk deg E := by
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) < (rk F : ℝ)),
    rk_mul_mumfordSlope (deg := deg) hpos, hrk, rk_mul_mumfordSlope (deg := deg) (hrk ▸ hpos)]
  exact deg_le_of_mono_of_rk_eq htors ι hrk

/-- Under torsion degree nonnegativity, if $E$ is slope semistable, then $\mu(F) \le \mu(E)$ holds
for every subobject $\iota : F \hookrightarrow E$ with $\mathrm{rk}(F) \ge 1$. -/
theorem IsSlopeSemistable.mumfordSlope_le_of_mono (htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T)
    {E F : 𝒞} (hE : IsSlopeSemistable rk deg E) (ι : F ⟶ E) [Mono ι] (hpos : 0 < rk F) :
    mumfordSlope rk deg F ≤ mumfordSlope rk deg E := by
  have hrk_le : rk F ≤ rk E := by have := IsShortExactAdditive.map_mono_add_cokernel rk ι; omega
  rcases lt_or_eq_of_le hrk_le with hlt | heq
  · exact hE.2.2 ι inferInstance hpos hlt
  · exact mumfordSlope_le_of_mono_of_rk_eq htors ι hpos heq

/-- **Morphism vanishing for decreasing slope**: under torsion degree nonnegativity, if $E_1, E_2$
are slope semistable with $\mu(E_1) > \mu(E_2)$, then every morphism $f : E_1 \to E_2$ is zero. -/
theorem eq_zero_of_isSlopeSemistable_of_mumfordSlope_lt
    (htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T)
    {E₁ E₂ : 𝒞} (h₁ : IsSlopeSemistable rk deg E₁) (h₂ : IsSlopeSemistable rk deg E₂)
    (hμ : mumfordSlope rk deg E₂ < mumfordSlope rk deg E₁) (f : E₁ ⟶ E₂) : f = 0 := by
  by_contra hf
  have hnot_zero_im : ¬ Limits.IsZero (Limits.image f) := fun hz ↦ hf (by
    rw [← Limits.image.fac f, hz.eq_of_tgt (Limits.factorThruImage f) 0, zero_comp])
  have hpos_im : 0 < rk (Limits.image f) :=
    ((h₂.1.of_mono (Limits.image.ι f)).rk_pos_iff_not_isZero).mpr hnot_zero_im
  have hle_im_E₂ := h₂.mumfordSlope_le_of_mono htors (Limits.image.ι f) hpos_im
  have hse := kernelImageShortComplex_shortExact f
  have hrk_sum : rk E₁ = rk (Limits.kernel f) + rk (Limits.image f) :=
    IsShortExactAdditive.map_shortExact (f := rk) hse
  have hle_E₁_im : mumfordSlope rk deg E₁ ≤ mumfordSlope rk deg (Limits.image f) := by
    rcases Nat.eq_zero_or_pos (rk (Limits.kernel f)) with hker0 | hker_pos
    · have hiso := (hse.isIso_g_iff).mpr (h₁.1.isZero_of_mono (kernel.ι f) hker0)
      exact le_of_eq (mumfordSlope_eq_of_iso (asIso (Limits.factorThruImage f)) h₁.2.1).2
    · have hlt : rk (Limits.kernel f) < rk E₁ := by omega
      exact (mumfordSlope_X₁_le_X₂_iff_X₂_le_X₃ hse hker_pos hpos_im).mp
        (h₁.2.2 (kernel.ι f) inferInstance hker_pos hlt)
  linarith

/-- **Schur rigidity at equal slope**: under torsion degree nonnegativity, if $E_1, E_2$ are slope
stable with $\mu(E_1) = \mu(E_2)$ and $f : E_1 \to E_2$ is nonzero, then $f$ is a monomorphism,
$\mathrm{rk}(E_1) = \mathrm{rk}(E_2)$, and $\deg(\mathrm{coker}\,f) = 0$. -/
theorem IsSlopeStable.mono_and_rk_eq_and_deg_cokernel_eq_zero
    (htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T)
    {E₁ E₂ : 𝒞} (h₁ : IsSlopeStable rk deg E₁) (h₂ : IsSlopeStable rk deg E₂)
    (hμ : mumfordSlope rk deg E₁ = mumfordSlope rk deg E₂) {f : E₁ ⟶ E₂} (hf : f ≠ 0) :
    Mono f ∧ rk E₁ = rk E₂ ∧ deg (Limits.cokernel f) = 0 := by
  have hnot_zero_im : ¬ Limits.IsZero (Limits.image f) := fun hz ↦ hf (by
    rw [← Limits.image.fac f, hz.eq_of_tgt (Limits.factorThruImage f) 0, zero_comp])
  have hpos_im : 0 < rk (Limits.image f) :=
    ((h₂.1.of_mono (Limits.image.ι f)).rk_pos_iff_not_isZero).mpr hnot_zero_im
  have hle_im_E₂ := h₂.isSlopeSemistable.mumfordSlope_le_of_mono htors (Limits.image.ι f) hpos_im
  have hse := kernelImageShortComplex_shortExact f
  have hrk_sum : rk E₁ = rk (Limits.kernel f) + rk (Limits.image f) :=
    IsShortExactAdditive.map_shortExact (f := rk) hse
  have hker0 : rk (Limits.kernel f) = 0 := by
    by_contra hker_ne; have hker_pos := Nat.pos_of_ne_zero hker_ne
    have hlt : rk (Limits.kernel f) < rk E₁ := by omega
    linarith [(mumfordSlope_X₁_lt_X₂_iff_X₂_lt_X₃ (deg := deg) hse hker_pos hpos_im).mp
      (h₁.2.2 (kernel.ι f) inferInstance hker_pos hlt)]
  have hiso_fac : IsIso (Limits.factorThruImage f) :=
    (hse.isIso_g_iff).mpr (h₁.1.isZero_of_mono (kernel.ι f) hker0)
  have hmono_f : Mono f := by
    rw [← Limits.image.fac f]; exact mono_comp (Limits.factorThruImage f) (Limits.image.ι f)
  have hrk_le : rk E₁ ≤ rk E₂ := by have := IsShortExactAdditive.map_mono_add_cokernel rk f; omega
  have hrk_eq : rk E₁ = rk E₂ := (lt_or_eq_of_le hrk_le).resolve_left fun hlt ↦
    (h₂.2.2 f hmono_f h₁.2.1 hlt).ne hμ
  have hdeg_eq : deg E₁ = deg E₂ := by
    rw [← rk_mul_mumfordSlope (deg := deg) h₁.2.1,
      ← rk_mul_mumfordSlope (deg := deg) h₂.2.1, hrk_eq, hμ]
  have hdeg_cok := IsShortExactAdditive.map_mono_add_cokernel deg f
  exact ⟨hmono_f, hrk_eq, by linarith⟩

/-- **Isomorphic Schur rigidity under rank purity**: if every object of rank zero is zero, then any
nonzero morphism between slope-stable objects of equal slope is an isomorphism. -/
theorem IsSlopeStable.isIso_of_mumfordSlope_eq (hpure : ∀ T : 𝒞, rk T = 0 → Limits.IsZero T)
    {E₁ E₂ : 𝒞} (h₁ : IsSlopeStable rk deg E₁) (h₂ : IsSlopeStable rk deg E₂)
    (hμ : mumfordSlope rk deg E₁ = mumfordSlope rk deg E₂) {f : E₁ ⟶ E₂} (hf : f ≠ 0) :
    IsIso f := by
  have htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T := fun T hT ↦ by
    rw [IsShortExactAdditive.map_zero (f := deg) T (hpure T hT)]
  obtain ⟨hmono, hrk_eq, -⟩ := h₁.mono_and_rk_eq_and_deg_cokernel_eq_zero htors h₂ hμ hf
  have hcok_rk := IsShortExactAdditive.map_mono_add_cokernel rk f
  exact ((cokernelSequence_shortExact f).isIso_f_iff).mpr (hpure (Limits.cokernel f) (by omega))

/-- A nonempty finite biproduct $E = \bigoplus_{i=1}^m G_i$ ($m \ge 1$) of slope-stable objects of
equal slope $\mu$ has $\mathrm{rk}(E) = \sum_{i=1}^m \mathrm{rk}(G_i) \ge 1$, $\mu(E) = \mu$, and
is slope polystable. -/
theorem isSlopePolystable_biproduct_of_isSlopeStable {m : ℕ} (hm : 0 < m)
    {G : Fin m → 𝒞} {μ : ℝ}
    (hG : ∀ i : Fin m, IsSlopeStable rk deg (G i) ∧ mumfordSlope rk deg (G i) = μ) :
    rk (⨁ G) = (∑ i : Fin m, rk (G i)) ∧ 0 < rk (⨁ G) ∧
      mumfordSlope rk deg (⨁ G) = μ ∧ IsSlopePolystable rk deg (⨁ G) := by
  have hrk : rk (⨁ G) = ∑ i : Fin m, rk (G i) := IsShortExactAdditive.map_biproduct_fin rk G
  have i0 : Fin m := ⟨0, hm⟩
  have hrk_pos : 0 < rk (⨁ G) := hrk ▸ lt_of_lt_of_le (hG i0).1.2.1
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (rk (G i))) (Finset.mem_univ i0))
  have hdeg : deg (⨁ G) = μ * (rk (⨁ G) : ℝ) := by
    rw [IsShortExactAdditive.map_biproduct_fin deg G, hrk, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← rk_mul_mumfordSlope (deg := deg) (hG i).1.2.1, (hG i).2, mul_comm]
  have hμ_eq : mumfordSlope rk deg (⨁ G) = μ := by
    rw [mumfordSlope_def, hdeg, mul_div_cancel_right₀ μ (Nat.cast_ne_zero.mpr hrk_pos.ne')]
  refine ⟨hrk, hrk_pos, hμ_eq, ⟨IsRankTorsionFree.biproduct_fin fun i ↦ (hG i).1.1,
    hrk_pos, m, hm, G, fun i ↦ ⟨(hG i).1, (hG i).2.trans hμ_eq.symm⟩, ⟨Iso.refl _⟩⟩⟩

/-- **Extension closure of equal-slope semistable objects**: under torsion degree nonnegativity, if
$0 \to E' \to E \to E'' \to 0$ is short exact and $E', E''$ are slope semistable of slope $\mu$,
then $E$ is slope semistable of slope $\mu$. -/
theorem isSlopeSemistable_of_shortExact (htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T)
    {S : ShortComplex 𝒞} (hS : S.ShortExact) {μ : ℝ}
    (h₁ : IsSlopeSemistable rk deg S.X₁) (h₃ : IsSlopeSemistable rk deg S.X₃)
    (hμ₁ : mumfordSlope rk deg S.X₁ = μ) (hμ₃ : mumfordSlope rk deg S.X₃ = μ) :
    IsSlopeSemistable rk deg S.X₂ ∧ mumfordSlope rk deg S.X₂ = μ := by
  have := hS.mono_f
  have htf := IsRankTorsionFree.of_shortExact hS h₁.1 h₃.1
  have hpos₂ : 0 < rk S.X₂ := lt_of_lt_of_le (by omega)
    (two_le_rk_X₂_of_shortExact hS h₁.2.1 h₃.2.1).2
  have hμ₂ : mumfordSlope rk deg S.X₂ = μ :=
    ((mumfordSlope_X₁_eq_X₂_iff hS h₁.2.1 h₃.2.1).mpr (hμ₁.trans hμ₃.symm)).symm.trans hμ₁
  refine ⟨⟨htf, hpos₂, fun F ι hι hposF _ ↦ ?_⟩, hμ₂⟩
  have : Mono ι := hι; rw [hμ₂]
  let g : F ⟶ S.X₃ := ι ≫ S.g
  have hse_g := kernelImageShortComplex_shortExact g
  have hrkF : rk F = rk (Limits.kernel g) + rk (Limits.image g) :=
    IsShortExactAdditive.map_shortExact (f := rk) hse_g
  have hk_comp : (kernel.ι g ≫ ι) ≫ S.g = 0 := by rw [assoc]; exact kernel.condition g
  let k' : Limits.kernel g ⟶ S.X₁ := hS.exact.lift (kernel.ι g ≫ ι) hk_comp
  have hk'_mono : Mono k' := by
    have : Mono (kernel.ι g ≫ ι) := mono_comp (kernel.ι g) ι
    exact mono_of_mono_fac (hS.exact.lift_f (kernel.ι g ≫ ι) hk_comp)
  rcases Nat.eq_zero_or_pos (rk (Limits.kernel g)) with hker0 | hker_pos
  · have hiso := (hse_g.isIso_g_iff).mpr ((htf.of_mono ι).isZero_of_mono (kernel.ι g) hker0)
    obtain ⟨hpos_im, hμ_eq⟩ :=
      mumfordSlope_eq_of_iso (deg := deg) (asIso (Limits.factorThruImage g)) hposF
    rw [hμ_eq, ← hμ₃]; exact h₃.mumfordSlope_le_of_mono htors (Limits.image.ι g) hpos_im
  · rcases Nat.eq_zero_or_pos (rk (Limits.image g)) with him0 | him_pos
    · have hiso := (hse_g.isIso_f_iff).mpr (h₃.1.isZero_of_mono (Limits.image.ι g) him0)
      rw [← (mumfordSlope_eq_of_iso (deg := deg) (asIso (kernel.ι g)) hker_pos).2, ← hμ₁]
      exact h₁.mumfordSlope_le_of_mono htors k' hker_pos
    · have hle_ker : mumfordSlope rk deg (Limits.kernel g) ≤ μ :=
        hμ₁ ▸ h₁.mumfordSlope_le_of_mono htors k' hker_pos
      have hle_im : mumfordSlope rk deg (Limits.image g) ≤ μ :=
        hμ₃ ▸ h₃.mumfordSlope_le_of_mono htors (Limits.image.ι g) him_pos
      have hw1 : 0 ≤ (rk (Limits.kernel g) : ℝ) / (rk F : ℝ) := by positivity
      have hw2 : 0 ≤ (rk (Limits.image g) : ℝ) / (rk F : ℝ) := by positivity
      have hw_sum : (rk (Limits.kernel g) : ℝ) / (rk F : ℝ) +
          (rk (Limits.image g) : ℝ) / (rk F : ℝ) = 1 := by
        rw [← add_div, ← Nat.cast_add, ← hrkF, div_self (Nat.cast_pos.mpr hposF).ne']
      have hconv : mumfordSlope rk deg F =
          ((rk (Limits.kernel g) : ℝ) / (rk F : ℝ)) * mumfordSlope rk deg (Limits.kernel g) +
            ((rk (Limits.image g) : ℝ) / (rk F : ℝ)) * mumfordSlope rk deg (Limits.image g) :=
        mumfordSlope_shortExact_eq_convex_comb (rk := rk) (deg := deg) hse_g hker_pos him_pos
      rw [hconv]
      refine le_trans (b := ((rk (Limits.kernel g) : ℝ) / (rk F : ℝ)) * μ +
          ((rk (Limits.image g) : ℝ) / (rk F : ℝ)) * μ) (by gcongr) (le_of_eq ?_)
      rw [← add_mul, hw_sum, one_mul]

private lemma isSlopeSemistable_biproduct_of_eq_slope (htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T)
    {J : Type} [Finite J] [Nonempty J] {G : J → 𝒞} {μ : ℝ}
    (hG : ∀ j : J, IsSlopeSemistable rk deg (G j) ∧ mumfordSlope rk deg (G j) = μ) :
    IsSlopeSemistable rk deg (⨁ G) ∧ mumfordSlope rk deg (⨁ G) = μ := by
  classical
  let _ := Fintype.ofFinite J
  suffices ∀ n : ℕ, ∀ {K : Type} [Fintype K] {H : K → 𝒞}, Fintype.card K = n + 1 →
      (∀ k : K, IsSlopeSemistable rk deg (H k) ∧ mumfordSlope rk deg (H k) = μ) →
      IsSlopeSemistable rk deg (⨁ H) ∧ mumfordSlope rk deg (⨁ H) = μ by
    have hpos := Fintype.card_pos (α := J); exact this (Fintype.card J - 1) (by omega) hG
  intro n; induction n with
  | zero =>
    intro K _ H hcard hH; classical
    obtain ⟨i⟩ : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    have hsub : IsEmpty {j : K // j ≠ i} :=
      Fintype.card_eq_zero_iff.mp (by have := card_subtype_ne i; omega)
    have hiso : IsIso (biproduct.π H i) := ((biproductSplitOff_shortExact H i).isIso_g_iff).mpr
      (isZero_biproduct_of_isEmpty (Subtype.restrict (fun j ↦ j ≠ i) H))
    have e : ⨁ H ≅ H i := asIso (biproduct.π H i)
    exact ⟨(isSlopeSemistable_iff_of_iso e).mpr (hH i).1,
      (mumfordSlope_eq_of_iso e.symm (hH i).1.2.1).2.symm.trans (hH i).2⟩
  | succ n ih =>
    intro K _ H hcard hH; classical
    obtain ⟨i⟩ : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    have hcard' : Fintype.card {j : K // j ≠ i} = n + 1 := by have := card_subtype_ne i; omega
    obtain ⟨hss_sub, hμ_sub⟩ := ih hcard' (H := Subtype.restrict (fun j ↦ j ≠ i) H)
      (fun j ↦ hH j.1)
    exact isSlopeSemistable_of_shortExact htors (biproductSplitOff_shortExact H i)
      hss_sub (hH i).1 hμ_sub (hH i).2

/-- **Hierarchy theorem** ($\text{polystable} \implies \text{semistable}$): under torsion degree
nonnegativity, every slope-polystable object in $\mathcal{C}$ is slope semistable. -/
theorem IsSlopePolystable.isSlopeSemistable (htors : ∀ T : 𝒞, rk T = 0 → 0 ≤ deg T)
    {E : 𝒞} (hE : IsSlopePolystable rk deg E) : IsSlopeSemistable rk deg E := by
  obtain ⟨_, _, m, hm, G, hG, ⟨e⟩⟩ := hE
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (isSlopeSemistable_iff_of_iso e).mpr
    (isSlopeSemistable_biproduct_of_eq_slope htors (G := G) (μ := mumfordSlope rk deg E)
      fun i ↦ ⟨(hG i).1.isSlopeSemistable, (hG i).2⟩).1

end SeeSawAndMonotonicity
end PolystableAndAbelianTheory

section QuiverTwoWitnesses

open Module

private noncomputable abbrev quiverTwoEvalMod (i : Discrete (Fin 2)) :
    (Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ) ⥤ ModuleCat.{0} ℚ :=
  ((evaluation (Discrete (Fin 2)) (FGModuleCat.{0} ℚ)).obj i) ⋙
    forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)

private lemma isShortExactAdditive_finrank_eval (i : Discrete (Fin 2)) :
    IsShortExactAdditive
      (fun X : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ ↦ finrank ℚ (X.obj i)) where
  map_zero Z hZ := by
    have hz_mod : Limits.IsZero ((Z.obj i).obj) := (quiverTwoEvalMod i).map_isZero hZ
    have h_id : (𝟙 ((Z.obj i).obj) : (Z.obj i).obj ⟶ (Z.obj i).obj) = 0 := hz_mod.eq_of_src _ _
    have : Subsingleton (Z.obj i) := ⟨fun x y ↦ by
      have hx : ModuleCat.Hom.hom (𝟙 ((Z.obj i).obj)) x = 0 := by rw [h_id]; rfl
      have hy : ModuleCat.Hom.hom (𝟙 ((Z.obj i).obj)) y = 0 := by rw [h_id]; rfl
      exact hx.trans hy.symm⟩
    exact finrank_zero_of_subsingleton
  map_shortExact {S} hS := by
    let S' := S.map (quiverTwoEvalMod i)
    have hS' : S'.ShortExact := hS.map_of_exact (quiverTwoEvalMod i)
    have _ : Module.Finite ℚ S'.X₂ := (S.X₂.obj i).property
    have hrn := LinearMap.finrank_range_add_finrank_ker S'.g.hom
    have hdim_g : finrank ℚ (LinearMap.range S'.g.hom) = finrank ℚ (S.X₃.obj i) := by
      rw [LinearMap.range_eq_top.mpr hS'.moduleCat_surjective_g]; exact finrank_top ℚ (S.X₃.obj i)
    have hdim_f : finrank ℚ (LinearMap.ker S'.g.hom) = finrank ℚ (S.X₁.obj i) := by
      rw [← hS'.exact.moduleCat_range_eq_ker]
      exact LinearMap.finrank_range_of_inj hS'.moduleCat_injective_f
    have hX₂ : finrank ℚ S'.X₂ = finrank ℚ (S.X₂.obj i) := rfl
    omega

/-- Rank function $\mathrm{rk}(X) = \dim_{\mathbb{Q}} X(0) + \dim_{\mathbb{Q}} X(1)$ on
`Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ`. -/
noncomputable def quiverTwoRk (X : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ) : ℕ :=
  finrank ℚ (X.obj ⟨0⟩) + finrank ℚ (X.obj ⟨1⟩)

/-- Definitional formula for `CategoryTheory.quiverTwoRk`. -/
theorem quiverTwoRk_def (X : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ) :
    quiverTwoRk X = finrank ℚ (X.obj ⟨0⟩) + finrank ℚ (X.obj ⟨1⟩) := rfl

/-- Degree function $\deg(X) = \dim_{\mathbb{Q}} X(1) \in \mathbb{R}$ on
`Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ`. -/
noncomputable def quiverTwoDeg (X : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ) : ℝ :=
  (finrank ℚ (X.obj ⟨1⟩) : ℝ)

/-- Definitional formula for `CategoryTheory.quiverTwoDeg`. -/
theorem quiverTwoDeg_def (X : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ) :
    quiverTwoDeg X = (finrank ℚ (X.obj ⟨1⟩) : ℝ) := rfl

/-- `quiverTwoRk` is a short-exact additive invariant on `Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ`. -/
scoped instance instIsShortExactAdditiveQuiverTwoRk : IsShortExactAdditive quiverTwoRk :=
  (isShortExactAdditive_finrank_eval ⟨0⟩).add (isShortExactAdditive_finrank_eval ⟨1⟩)

/-- `quiverTwoDeg` is a short-exact additive invariant on `Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ`. -/
scoped instance instIsShortExactAdditiveQuiverTwoDeg : IsShortExactAdditive quiverTwoDeg :=
  (isShortExactAdditive_finrank_eval ⟨1⟩).comp_addMonoidHom (Nat.castAddMonoidHom ℝ)

/-- Every object of rank zero in `Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ` is a zero object. -/
theorem isZero_of_quiverTwoRk_eq_zero {X : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ}
    (hX : quiverTwoRk X = 0) : Limits.IsZero X := by
  rw [quiverTwoRk_def] at hX
  have hs0 : Subsingleton (X.obj ⟨0⟩) := (finrank_zero_iff (R := ℚ)).mp (by omega)
  have hs1 : Subsingleton (X.obj ⟨1⟩) := (finrank_zero_iff (R := ℚ)).mp (by omega)
  rw [Limits.IsZero.iff_id_eq_zero]
  ext ⟨i⟩ x; fin_cases i
  · exact @Subsingleton.elim _ hs0 _ _
  · exact @Subsingleton.elim _ hs1 _ _

/-- Every object in `Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ` is `quiverTwoRk`-torsion-free. -/
theorem isRankTorsionFree_quiverTwoRk (X : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ) :
    IsRankTorsionFree quiverTwoRk X := fun _ _ _ hF ↦ isZero_of_quiverTwoRk_eq_zero hF

/-- Concrete pair object $( \mathbb{Q}^{d_0}, \mathbb{Q}^{d_1} )$ in
`Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ`. -/
noncomputable def quiverTwoPair (d₀ d₁ : ℕ) : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ :=
  Discrete.functor ![FGModuleCat.of ℚ (Fin d₀ → ℚ), FGModuleCat.of ℚ (Fin d₁ → ℚ)]

/-- Rank of the concrete pair object `quiverTwoPair d₀ d₁` equals `d₀ + d₁`. -/
@[simp] theorem quiverTwoRk_quiverTwoPair (d₀ d₁ : ℕ) :
    quiverTwoRk (quiverTwoPair d₀ d₁) = d₀ + d₁ := by
  change finrank ℚ (Fin d₀ → ℚ) + finrank ℚ (Fin d₁ → ℚ) = d₀ + d₁
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- Degree of the concrete pair object `quiverTwoPair d₀ d₁` equals `d₁`. -/
@[simp] theorem quiverTwoDeg_quiverTwoPair (d₀ d₁ : ℕ) :
    quiverTwoDeg (quiverTwoPair d₀ d₁) = (d₁ : ℝ) := by
  change (finrank ℚ (Fin d₁ → ℚ) : ℝ) = (d₁ : ℝ); rw [Module.finrank_fin_fun]

/-- Concrete slope-stable witness $(0, \mathbb{Q})$ of rank $1$ and slope $1$. -/
noncomputable def quiverTwoStableWitness : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ :=
  quiverTwoPair 0 1

/-- `quiverTwoStableWitness` is slope stable for `(quiverTwoRk, quiverTwoDeg)`. -/
theorem isSlopeStable_quiverTwoStableWitness :
    IsSlopeStable quiverTwoRk quiverTwoDeg quiverTwoStableWitness :=
  isSlopeStable_of_rk_eq_one quiverTwoDeg (isRankTorsionFree_quiverTwoRk _)
    (by simp [quiverTwoStableWitness])

/-- Concrete strictly slope-polystable witness $\bigoplus_{i \in \mathrm{Fin}\,2} (0, \mathbb{Q})$
of rank $2$ and slope $1$. -/
noncomputable def quiverTwoPolystableWitness : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ :=
  ⨁ (fun _ : Fin 2 ↦ quiverTwoStableWitness)

/-- `quiverTwoPolystableWitness` is slope polystable but not slope stable. -/
theorem isSlopePolystable_and_not_stable_quiverTwoPolystableWitness :
    IsSlopePolystable quiverTwoRk quiverTwoDeg quiverTwoPolystableWitness ∧
      ¬ IsSlopeStable quiverTwoRk quiverTwoDeg quiverTwoPolystableWitness := by
  have hrkS : quiverTwoRk quiverTwoStableWitness = 1 := by simp [quiverTwoStableWitness]
  have hμS : mumfordSlope quiverTwoRk quiverTwoDeg quiverTwoStableWitness = 1 := by
    simp [mumfordSlope_def, quiverTwoStableWitness]
  obtain ⟨hrkP, _, hμP, hpoly⟩ := isSlopePolystable_biproduct_of_isSlopeStable (m := 2) (by omega)
    (G := fun _ : Fin 2 ↦ quiverTwoStableWitness) (μ := 1)
    fun _ ↦ ⟨isSlopeStable_quiverTwoStableWitness, hμS⟩
  refine ⟨hpoly, fun hstab ↦ ?_⟩
  have hrkP_val : quiverTwoRk quiverTwoPolystableWitness = 2 := by
    change quiverTwoRk (⨁ fun _ : Fin 2 ↦ quiverTwoStableWitness) = 2; rw [hrkP]; simp [hrkS]
  have hmono_ι : Mono (biproduct.ι (fun _ : Fin 2 ↦ quiverTwoStableWitness) 0) :=
    mono_of_mono_fac (biproduct.ι_π_self (fun _ : Fin 2 ↦ quiverTwoStableWitness) 0)
  have hlt := hstab.2.2 (biproduct.ι (fun _ : Fin 2 ↦ quiverTwoStableWitness) 0) hmono_ι
    (by omega) (by omega)
  change mumfordSlope quiverTwoRk quiverTwoDeg quiverTwoStableWitness <
    mumfordSlope quiverTwoRk quiverTwoDeg (⨁ fun _ : Fin 2 ↦ quiverTwoStableWitness) at hlt
  linarith

/-- Concrete slope-unstable witness $(\mathbb{Q}, 0) \oplus (0, \mathbb{Q})$ of rank $2$ and slope
$1/2$. -/
noncomputable def quiverTwoUnstableWitness : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ :=
  quiverTwoPair 1 0 ⊞ quiverTwoStableWitness

/-- `quiverTwoUnstableWitness` is `quiverTwoRk`-torsion-free of positive rank $2$, but is not slope
semistable because `biprod.inr : (0, ℚ) ⟶ (ℚ, 0) ⊞ (0, ℚ)` has slope $1 > 1/2$. -/
theorem not_isSlopeSemistable_quiverTwoUnstableWitness :
    IsRankTorsionFree quiverTwoRk quiverTwoUnstableWitness ∧
      0 < quiverTwoRk quiverTwoUnstableWitness ∧
      ¬ IsSlopeSemistable quiverTwoRk quiverTwoDeg quiverTwoUnstableWitness := by
  have hrkS : quiverTwoRk quiverTwoStableWitness = 1 := by simp [quiverTwoStableWitness]
  have hrkU : quiverTwoRk quiverTwoUnstableWitness = 2 := by
    rw [quiverTwoUnstableWitness, IsShortExactAdditive.map_biprod quiverTwoRk]; simp [hrkS]
  have hdegU : quiverTwoDeg quiverTwoUnstableWitness = 1 := by
    rw [quiverTwoUnstableWitness, IsShortExactAdditive.map_biprod quiverTwoDeg]
    simp [quiverTwoStableWitness]
  refine ⟨isRankTorsionFree_quiverTwoRk _, by omega, fun hss ↦ ?_⟩
  have hmono_inr : Mono (biprod.inr : quiverTwoStableWitness ⟶ quiverTwoUnstableWitness) :=
    mono_of_mono_fac (biprod.inr_snd : (biprod.inr : quiverTwoStableWitness ⟶ _) ≫ biprod.snd = _)
  have hle := hss.2.2 (biprod.inr : quiverTwoStableWitness ⟶ quiverTwoUnstableWitness)
    hmono_inr (by omega) (by omega)
  rw [mumfordSlope_def, mumfordSlope_def, hrkU, hdegU, hrkS] at hle
  simp only [quiverTwoStableWitness, quiverTwoDeg_quiverTwoPair, Nat.cast_one, div_one] at hle
  norm_num at hle

/-- Nontrivial witness summary separating `IsSlopeStable`, `IsSlopePolystable ∧ ¬ IsSlopeStable`,
and `IsRankTorsionFree ∧ 0 < rk ∧ ¬ IsSlopeSemistable` over `Nontrivial ℚ`. -/
theorem exists_nontrivial_slopeStability_witnesses : Nontrivial ℚ ∧
    (∃ S : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ, IsSlopeStable quiverTwoRk quiverTwoDeg S) ∧
    (∃ P : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ,
      IsSlopePolystable quiverTwoRk quiverTwoDeg P ∧ ¬ IsSlopeStable quiverTwoRk quiverTwoDeg P) ∧
    (∃ U : Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ, IsRankTorsionFree quiverTwoRk U ∧
      0 < quiverTwoRk U ∧ ¬ IsSlopeSemistable quiverTwoRk quiverTwoDeg U) :=
  ⟨inferInstance, ⟨quiverTwoStableWitness, isSlopeStable_quiverTwoStableWitness⟩,
    ⟨quiverTwoPolystableWitness, isSlopePolystable_and_not_stable_quiverTwoPolystableWitness⟩,
    ⟨quiverTwoUnstableWitness, not_isSlopeSemistable_quiverTwoUnstableWitness⟩⟩

end QuiverTwoWitnesses
end CategoryTheory
