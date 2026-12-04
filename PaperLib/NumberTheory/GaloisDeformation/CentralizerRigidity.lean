module

public import PaperLib.NumberTheory.GaloisDeformation.FramedLift
public import PaperLib.NumberTheory.GaloisDeformation.TruncatedPolynomial
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

/-!
# Scalar Centralizers, Artinian Socle Rigidity, and Mazur's `(H_4)` Theorem

For a residual representation `ρ₀ : G →* GL n k` of a monoid `G` over a residue field `k`, this
module defines the scalar-commutant condition `HasScalarCentralizer`, proves Mazur's Artinian socle
centralizer rigidity theorem across all Artinian local augmented `Λ`-algebras `A`, deduces the
strong surjective pullback property (and hence Schlessinger's `(H_4)`) for `Deformation ρ₀`, and
constructs explicit rank-two positive and negative witnesses including failure of `(H_4)` along the
small extension `k[X]/(X^3) ⟶ k[ε]`.

## Main declarations

* `GaloisDeformation.HasScalarCentralizer`, `GaloisDeformation.hasScalarCentralizer_iff`,
  `GaloisDeformation.HasScalarCentralizer.of_surjective`:
  scalar-commutant predicate on `ρ₀ : G →* GL n R` and invariance along surjective monoid maps.
* `GaloisDeformation.commutant_framedLift_eq_scalar`,
  `GaloisDeformation.smul_framedLift_eq_self_iff`,
  `GaloisDeformation.exists_smul_eq_self_mapKerAugmentationGL_of_surjective`,
  `GaloisDeformation.deformationPullbackBijective_of_hasScalarCentralizer`,
  `GaloisDeformation.deformationPullbackEquivOfHasScalarCentralizer`:
  Mazur's Artinian socle centralizer rigidity theorem, exact characterization and surjection-lifting
  of congruence-kernel centralizers, and strong surjective pullback bijectivity for
  `Deformation ρ₀`.
* `GaloisDeformation.standardTwoDimRep`, `GaloisDeformation.hasScalarCentralizer_standardTwoDimRep`,
  `GaloisDeformation.not_hasScalarCentralizer_trivialTwoDim`,
  `GaloisDeformation.not_injective_deformationPullbackComparison_trivial`:
  rank-two positive and negative witnesses for `HasScalarCentralizer` and explicit small-extension
  counterexample to `(H_4)` for the trivial representation of `Multiplicative ℤ`.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation

universe uG

namespace GaloisDeformation

/-! ### Scalar commutant predicate -/

section ScalarCentralizerDef

variable {R : Type*} [CommRing R] {G H : Type*} [Monoid G] [Monoid H]
  {n : Type*} [DecidableEq n] [Fintype n]

/-- A representation `ρ₀ : G →* GL_n(R)` has *scalar centralizer* (or *scalar commutant*) if
every matrix `X ∈ M_n(R)` commuting with `ρ₀(g)` for all `g ∈ G` has the form `Matrix.scalar n c`
for some `c ∈ R`. -/
def HasScalarCentralizer (ρ₀ : G →* Matrix.GeneralLinearGroup n R) : Prop :=
  ∀ X : Matrix n n R,
    (∀ g : G, (ρ₀ g : Matrix n n R) * X = X * (ρ₀ g : Matrix n n R)) →
      ∃ c : R, X = Matrix.scalar n c

/-- Unfolding characterization of `GaloisDeformation.HasScalarCentralizer`: every matrix in
`M_n(R)` commuting with all `ρ₀ g` has the form `Matrix.scalar n c`. -/
@[simp, grind =] theorem hasScalarCentralizer_iff {ρ₀ : G →* Matrix.GeneralLinearGroup n R} :
    HasScalarCentralizer ρ₀ ↔ ∀ X : Matrix n n R,
      (∀ g : G, (ρ₀ g : Matrix n n R) * X = X * (ρ₀ g : Matrix n n R)) →
        ∃ c : R, X = Matrix.scalar n c := Iff.rfl

/-- Precomposing `ρ₀` with a surjective monoid homomorphism preserves `HasScalarCentralizer`. -/
theorem HasScalarCentralizer.of_surjective {ρ₀ : G →* Matrix.GeneralLinearGroup n R}
    (hρ₀ : HasScalarCentralizer ρ₀) {ι : H →* G} (hι : Function.Surjective ι) :
    HasScalarCentralizer (ρ₀.comp ι) := fun X hX ↦
  hρ₀ X fun g ↦ by obtain ⟨h, rfl⟩ := hι g; exact hX h

end ScalarCentralizerDef

/-! ### Mazur's Artinian socle centralizer rigidity and `(H_4)` bijectivity -/

private lemma exists_smul_ne_zero_mem_socle {n R : Type*} [CommRing R] (I : Ideal R) :
    ∀ (r : ℕ) {X : Matrix n n R}, (∀ s ∈ I ^ r, s • X = 0) → X ≠ 0 →
      ∃ s : R, s • X ≠ 0 ∧ ∀ m ∈ I, m • (s • X) = 0
  | 0, _, h0, hX => False.elim <| hX <| by
      simpa using h0 1 (by rw [pow_zero, Ideal.one_eq_top]; trivial)
  | r + 1, X, hr, hX => by
      classical
      by_cases hk : ∀ s ∈ I ^ r, s • X = 0
      · exact exists_smul_ne_zero_mem_socle I r hk hX
      · push Not at hk; obtain ⟨s, hs, hsX⟩ := hk
        exact ⟨s, hsX, fun m hm ↦ by
          rw [smul_smul, mul_comm]; exact hr (s * m) (pow_succ I r ▸ Ideal.mul_mem_mul hs hm)⟩

section Rigidity

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

private def artinSocle (A : ArtinLocalAlg Λ k) : Submodule A.obj.left A.obj.left where
  carrier := { z : A.obj.left | ∀ m ∈ maximalIdeal A.obj.left, m * z = 0 }
  zero_mem' m _ := mul_zero m
  add_mem' {x y} hx hy m hm := by rw [mul_add, hx m hm, hy m hm, add_zero]
  smul_mem' c {x} hx m hm := by
    rw [smul_eq_mul, ← mul_assoc, mul_comm m c, mul_assoc, hx m hm, mul_zero]

private lemma mul_eq_surjInv_mul_of_mem_artinSocle {A : ArtinLocalAlg Λ k} (a : A.obj.left)
    (z : artinSocle A) :
    a * z.1 = Function.surjInv A.augmentation_surjective (A.augmentation a) * z.1 := by
  have hm : a - Function.surjInv A.augmentation_surjective (A.augmentation a) ∈
      maximalIdeal A.obj.left := by
    rw [← A.augmentation_eq_zero_iff, map_sub, Function.surjInv_eq A.augmentation_surjective,
      sub_self]
  exact sub_eq_zero.mp (by simpa [sub_mul] using z.2 _ hm)

private noncomputable instance instModuleArtinSocle (A : ArtinLocalAlg Λ k) :
    Module k (artinSocle A) where
  smul c z :=
    ⟨Function.surjInv A.augmentation_surjective c * z.1, (artinSocle A).smul_mem _ z.2⟩
  one_smul z := Subtype.ext <| by
    change Function.surjInv A.augmentation_surjective 1 * z.1 = z.1
    rw [← map_one A.augmentation, ← mul_eq_surjInv_mul_of_mem_artinSocle, one_mul]
  mul_smul c₁ c₂ z := Subtype.ext <| by
    set a₁ := Function.surjInv A.augmentation_surjective c₁
    set a₂ := Function.surjInv A.augmentation_surjective c₂
    have hc₁ := (Function.surjInv_eq A.augmentation_surjective c₁).symm
    have hc₂ := (Function.surjInv_eq A.augmentation_surjective c₂).symm
    change Function.surjInv A.augmentation_surjective (c₁ * c₂) * z.1 = a₁ * (a₂ * z.1)
    rw [hc₁, hc₂, ← map_mul, ← mul_eq_surjInv_mul_of_mem_artinSocle, mul_assoc]
  smul_zero _ := Subtype.ext (mul_zero _)
  smul_add _ z₁ z₂ := Subtype.ext (mul_add _ z₁.1 z₂.1)
  add_smul c₁ c₂ z := Subtype.ext <| by
    set a₁ := Function.surjInv A.augmentation_surjective c₁
    set a₂ := Function.surjInv A.augmentation_surjective c₂
    have hc₁ := (Function.surjInv_eq A.augmentation_surjective c₁).symm
    have hc₂ := (Function.surjInv_eq A.augmentation_surjective c₂).symm
    change Function.surjInv A.augmentation_surjective (c₁ + c₂) * z.1 = a₁ * z.1 + a₂ * z.1
    rw [hc₁, hc₂, ← map_add, ← mul_eq_surjInv_mul_of_mem_artinSocle, add_mul]
  zero_smul z := Subtype.ext <| by
    change Function.surjInv A.augmentation_surjective 0 * z.1 = 0
    rw [← map_zero A.augmentation, ← mul_eq_surjInv_mul_of_mem_artinSocle, zero_mul]

omit [DecidableEq n] in
private lemma phi_sum_artinSocle {A : ArtinLocalAlg Λ k} (φ : Module.Dual k (artinSocle A))
    (a : n → A.obj.left) (z : n → artinSocle A)
    (hmem : (∑ l : n, a l * (z l).1) ∈ artinSocle A) :
    φ ⟨∑ l : n, a l * (z l).1, hmem⟩ = ∑ l : n, A.augmentation (a l) * φ (z l) := by
  have hsum : (⟨∑ l : n, a l * (z l).1, hmem⟩ : artinSocle A) =
      ∑ l : n, A.augmentation (a l) • z l := by
    apply Subtype.ext; rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun l _ ↦ mul_eq_surjInv_mul_of_mem_artinSocle (a l) (z l)
  rw [hsum, map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [map_smul, smul_eq_mul]

/-- **Mazur's Artinian socle centralizer rigidity theorem.** If `ρ₀ : G →* GL_n(k)` has scalar
centralizer over `k`, then for every `A : ArtinLocalAlg Λ k` and every framed lifting
`ρ : FramedLift ρ₀ A`, every matrix `M ∈ M_n(A)` commuting with all `ρ(g)` is scalar. -/
theorem commutant_framedLift_eq_scalar {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    (hρ₀ : HasScalarCentralizer ρ₀) (A : ArtinLocalAlg Λ k) (ρ : FramedLift ρ₀ A)
    (M : Matrix n n A.obj.left)
    (hM : ∀ g : G, (ρ.hom g : Matrix n n A.obj.left) * M =
      M * (ρ.hom g : Matrix n n A.obj.left)) :
    ∃ a : A.obj.left, M = Matrix.scalar n a := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    refine ⟨M i₀ i₀, sub_eq_zero.mp ?_⟩
    set X : Matrix n n A.obj.left := M - Matrix.scalar n (M i₀ i₀)
    by_contra hX0
    have hXcomm (g : G) : (ρ.hom g : Matrix n n A.obj.left) * X =
        X * (ρ.hom g : Matrix n n A.obj.left) := by
      simp only [X, Matrix.mul_sub, Matrix.sub_mul, hM g,
        Matrix.scalar_comm (M i₀ i₀) (Commute.all _)]
    have hXi₀ : X i₀ i₀ = 0 := by simp [X]
    obtain ⟨N, hN⟩ : IsNilpotent (maximalIdeal A.obj.left) :=
      ringJacobson_eq_maximalIdeal A.obj.left ▸ IsArtinianRing.isNilpotent_jacobson A.obj.left
    obtain ⟨s, hsX, hsoc⟩ := exists_smul_ne_zero_mem_socle (maximalIdeal A.obj.left) N
      (fun s hs ↦ by rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at hs; rw [hs, zero_smul]) hX0
    set Y : Matrix n n A.obj.left := s • X
    let Ys : n → n → artinSocle A := fun i j ↦
      ⟨Y i j, fun m hm ↦ by simpa using congrFun (congrFun (hsoc m hm) i) j⟩
    have hY0 : ∃ i₁ j₁ : n, Ys i₁ j₁ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsX (Matrix.ext fun i j ↦ congrArg Subtype.val (hall i j))
    obtain ⟨i₁, j₁, hY₁⟩ := hY0
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hY₁
    let Ybar : Matrix n n k := Matrix.of fun i j ↦ φ (Ys i j)
    have hYbar_comm (g : G) :
        (ρ₀ g : Matrix n n k) * Ybar = Ybar * (ρ₀ g : Matrix n n k) := by
      ext i j; simp only [Ybar, Matrix.mul_apply, Matrix.of_apply]
      have hmemL :
          (∑ l : n, (ρ.hom g : Matrix n n A.obj.left) i l * (Ys l j).1) ∈ artinSocle A :=
        Submodule.sum_mem _ fun l _ ↦ (artinSocle A).smul_mem _ (Ys l j).2
      have hmemR :
          (∑ l : n, (ρ.hom g : Matrix n n A.obj.left) l j * (Ys i l).1) ∈ artinSocle A :=
        Submodule.sum_mem _ fun l _ ↦ (artinSocle A).smul_mem _ (Ys i l).2
      have hYmat : (ρ.hom g : Matrix n n A.obj.left) * Y =
          Y * (ρ.hom g : Matrix n n A.obj.left) := by
        simp only [Y, Matrix.mul_smul, Matrix.smul_mul, hXcomm g]
      have hYcomm := congrFun (congrFun hYmat i) j
      simp only [Matrix.mul_apply] at hYcomm
      have heq : (⟨∑ l : n, (ρ.hom g : Matrix n n A.obj.left) i l * (Ys l j).1, hmemL⟩ :
          artinSocle A) =
          ⟨∑ l : n, (ρ.hom g : Matrix n n A.obj.left) l j * (Ys i l).1, hmemR⟩ :=
        Subtype.ext <| hYcomm.trans <| Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      have hL := phi_sum_artinSocle φ (fun l ↦ (ρ.hom g : Matrix n n A.obj.left) i l)
        (fun l ↦ Ys l j) hmemL
      have hR := phi_sum_artinSocle φ (fun l ↦ (ρ.hom g : Matrix n n A.obj.left) l j)
        (fun l ↦ Ys i l) hmemR
      simp only [FramedLift.augmentation_hom_apply] at hL hR
      rw [← hL, heq, hR]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    obtain ⟨c, hc⟩ := hρ₀ Ybar hYbar_comm
    have hc0 : c = 0 := by
      have hi₀ := congrFun (congrFun hc i₀) i₀
      have hYi₀ : Ys i₀ i₀ = 0 := Subtype.ext (by simp [Ys, Y, hXi₀])
      simpa [Ybar, hYi₀] using hi₀.symm
    have hne := congrFun (congrFun hc i₁) j₁
    rw [hc0, map_zero, Matrix.zero_apply] at hne; exact hφ (by simpa [Ybar] using hne)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨0, Matrix.ext fun i _ ↦ IsEmpty.elim this i⟩

/-- Under `HasScalarCentralizer ρ₀` (and for any index type `n`, in particular when `n` is
nonempty), an element `u : kerAugmentationGL n A` centralizes `ρ : FramedLift ρ₀ A` if and only
if `u = scalarOneAddMaximal A m hm` for some `m ∈ 𝔪_A`. -/
theorem smul_framedLift_eq_self_iff {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    (hρ₀ : HasScalarCentralizer ρ₀) {A : ArtinLocalAlg Λ k} {ρ : FramedLift ρ₀ A}
    {u : kerAugmentationGL n A} :
    u • ρ = ρ ↔
      ∃ m : A.obj.left, ∃ hm : m ∈ maximalIdeal A.obj.left,
        u = scalarOneAddMaximal A m hm := by
  refine ⟨fun hu ↦ ?_,
    fun ⟨m, hm, hmu⟩ ↦ hmu ▸ FramedLift.scalarOneAddMaximal_smul m hm ρ⟩
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    have hcomm : ∀ g : G, (ρ.hom g : Matrix n n A.obj.left) * (u.1 : Matrix n n A.obj.left) =
        (u.1 : Matrix n n A.obj.left) * (ρ.hom g : Matrix n n A.obj.left) := fun g ↦ by
      have hg : u.1 * ρ.hom g * u.1⁻¹ = ρ.hom g := by
        simpa only [FramedLift.smul_hom_apply] using congrArg (fun ρ' ↦ ρ'.hom g) hu
      exact (congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hg)).symm
    obtain ⟨a, ha⟩ := commutant_framedLift_eq_scalar hρ₀ A ρ u.1 hcomm
    have hm : a - 1 ∈ maximalIdeal A.obj.left := by
      have hi₀ := (mem_kerAugmentationGL_iff (u := u.1)).mp u.2 i₀ i₀
      rwa [ha, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi₀
    refine ⟨a - 1, hm, Subtype.ext <| Units.ext ?_⟩
    rw [ha, val_coe_scalarOneAddMaximal, add_sub_cancel]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨0, Ideal.zero_mem _, Subtype.ext (Matrix.GeneralLinearGroup.ext
      fun i _ ↦ IsEmpty.elim this i)⟩

/-- Under `HasScalarCentralizer ρ₀`, along any surjective morphism `f : A' ⟶ A` in
`ArtinLocalAlg Λ k`, every element of `kerAugmentationGL n A` centralizing `FramedLift.map f ρ'`
lifts along `mapKerAugmentationGL f` to an element of `kerAugmentationGL n A'` centralizing
`ρ'`. -/
theorem exists_smul_eq_self_mapKerAugmentationGL_of_surjective
    {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀)
    {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (hf : Function.Surjective f.hom.left.hom)
    (ρ' : FramedLift ρ₀ A') {u : kerAugmentationGL n A}
    (hu : u • FramedLift.map f ρ' = FramedLift.map f ρ') :
    ∃ u' : kerAugmentationGL n A', u' • ρ' = ρ' ∧ mapKerAugmentationGL f u' = u := by
  obtain ⟨m, hm, rfl⟩ := (smul_framedLift_eq_self_iff hρ₀).mp hu
  obtain ⟨m', hm', rfl⟩ := maximalIdeal_map_surjective_of_surjective f hf m hm
  exact ⟨scalarOneAddMaximal A' m' hm', FramedLift.scalarOneAddMaximal_smul m' hm' ρ',
    mapKerAugmentationGL_scalarOneAddMaximal f m' hm'⟩

/-- **Mazur's `(H_4)` and strong surjective pullback theorem.** If `ρ₀` has scalar centralizer
over `k`, then `deformationPullbackComparison ρ₀ f g hg` is bijective for every morphism
`f : A' ⟶ A` and every surjective morphism `g : A'' ⟶ A` in `ArtinLocalAlg Λ k`. -/
theorem deformationPullbackBijective_of_hasScalarCentralizer
    {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (deformationPullbackComparison ρ₀ f g hg) :=
  deformationPullbackBijective_of_centralizer_surj ρ₀ f g hg fun ρ'' _ hw ↦
    exists_smul_eq_self_mapKerAugmentationGL_of_surjective hρ₀ g hg ρ'' hw

/-- Bundled equivalence `Deformation ρ₀ (A' ×_A A'') ≃`
`Deformation ρ₀ A' ×_{Deformation ρ₀ A} Deformation ρ₀ A''` under `HasScalarCentralizer ρ₀`
for any surjective `g : A'' ⟶ A`. -/
noncomputable def deformationPullbackEquivOfHasScalarCentralizer
    {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Deformation ρ₀ (ArtinLocalAlg.pullback f g hg) ≃
      { p : Deformation ρ₀ A' × Deformation ρ₀ A'' //
        Deformation.map f p.1 = Deformation.map g p.2 } :=
  Equiv.ofBijective (deformationPullbackComparison ρ₀ f g hg)
    (deformationPullbackBijective_of_hasScalarCentralizer hρ₀ f g hg)

/-- Evaluating `deformationPullbackEquivOfHasScalarCentralizer` agrees with
`deformationPullbackComparison`. -/
@[simp] theorem deformationPullbackEquivOfHasScalarCentralizer_apply
    {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    (x : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    deformationPullbackEquivOfHasScalarCentralizer hρ₀ f g hg x =
      deformationPullbackComparison ρ₀ f g hg x := (rfl)

end Rigidity

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

open Polynomial

/-- Two-dimensional representation of `FreeMonoid Bool` over `k` sending `false` to the coordinate
swap matrix and `true` to the elementary upper-triangular transvection. -/
def standardTwoDimRep (k : Type*) [Field k] :
    FreeMonoid Bool →* Matrix.GeneralLinearGroup (Fin 2) k :=
  FreeMonoid.lift fun b ↦
    if b then Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) (1 : k)
    else Matrix.GeneralLinearGroup.swap k (0 : Fin 2) 1

/-- Matrix entries of `standardTwoDimRep k` on the generator `FreeMonoid.of false`. -/
@[simp] theorem standardTwoDimRep_of_false_apply (k : Type*) [Field k] (i j : Fin 2) :
    (standardTwoDimRep k (FreeMonoid.of false) : Matrix (Fin 2) (Fin 2) k) i j =
      if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [standardTwoDimRep, Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- Matrix entries of `standardTwoDimRep k` on the generator `FreeMonoid.of true`. -/
@[simp] theorem standardTwoDimRep_of_true_apply (k : Type*) [Field k] (i j : Fin 2) :
    (standardTwoDimRep k (FreeMonoid.of true) : Matrix (Fin 2) (Fin 2) k) i j =
      if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [standardTwoDimRep, Matrix.transvection, Matrix.single]

/-- Over any field `k`, `standardTwoDimRep k` has scalar centralizer. -/
theorem hasScalarCentralizer_standardTwoDimRep (k : Type*) [Field k] :
    HasScalarCentralizer (standardTwoDimRep k) := by
  rw [hasScalarCentralizer_iff]; intro X hX
  have hT := hX (FreeMonoid.of true); have hS := hX (FreeMonoid.of false)
  have h10 : X 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hT 0) 0
  have hdiag : X 1 1 = X 0 0 := by
    have h := congrFun (congrFun hT 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, standardTwoDimRep_of_true_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, and_self, mul_one, one_mul] at h
    linear_combination h
  have h01 : X 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using
      (congrFun (congrFun hS 0) 0).symm
  refine ⟨X 0 0, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag]

/-- Over any field `k`, the trivial two-dimensional representation `1 : Multiplicative ℤ →*
GL (Fin 2) k` fails `HasScalarCentralizer`. -/
theorem not_hasScalarCentralizer_trivialTwoDim (k : Type*) [Field k] :
    ¬ HasScalarCentralizer (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k) := by
  rw [hasScalarCentralizer_iff]; intro h
  let E : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  obtain ⟨c, hc⟩ := h E (fun _ ↦ by simp)
  have hc0 : c = 0 := by simpa [E] using (congrFun (congrFun hc 0) 0).symm
  have h01 := congrFun (congrFun hc 0) 1
  rw [hc0, map_zero, Matrix.zero_apply] at h01; simp [E] at h01

private noncomputable def zFramedLiftOfKer {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {B : ArtinLocalAlg Λ k} (u : kerAugmentationGL (Fin 2) B) :
    FramedLift (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k) B where
  hom := zpowersHom (Matrix.GeneralLinearGroup (Fin 2) B.obj.left) u.1
  augmentation_map γ := by
    rw [zpowersHom_apply, map_zpow]; simp

@[simp] private lemma zFramedLiftOfKer_hom_apply {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {B : ArtinLocalAlg Λ k} (u : kerAugmentationGL (Fin 2) B)
    (γ : Multiplicative ℤ) :
    (zFramedLiftOfKer u).hom γ = u.1 ^ Multiplicative.toAdd γ := zpowersHom_apply _ u.1 γ

private lemma smul_zFramedLiftOfKer_iff {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {B : ArtinLocalAlg Λ k} (u M₁ M₂ : kerAugmentationGL (Fin 2) B) :
    u • zFramedLiftOfKer M₁ = zFramedLiftOfKer M₂ ↔
      (u.1 : Matrix (Fin 2) (Fin 2) B.obj.left) * (M₁.1 : Matrix (Fin 2) (Fin 2) B.obj.left) =
        (M₂.1 : Matrix (Fin 2) (Fin 2) B.obj.left) *
          (u.1 : Matrix (Fin 2) (Fin 2) B.obj.left) := by
  constructor
  · intro h
    have h1 : u.1 * M₁.1 * u.1⁻¹ = M₂.1 := by
      simpa only [FramedLift.smul_hom_apply, zFramedLiftOfKer_hom_apply, toAdd_ofAdd,
        zpow_one] using congrArg (fun ρ ↦ ρ.hom (Multiplicative.ofAdd 1)) h
    simpa only [Units.val_mul] using congrArg Units.val (mul_inv_eq_iff_eq_mul.mp h1)
  · intro hmat
    have hconj : u.1 * M₁.1 * u.1⁻¹ = M₂.1 := mul_inv_eq_of_eq_mul (Units.ext hmat)
    apply FramedLift.ext; apply MonoidHom.ext; intro γ
    rw [FramedLift.smul_hom_apply, zFramedLiftOfKer_hom_apply, zFramedLiftOfKer_hom_apply]
    change (MulAut.conj u.1) (M₁.1 ^ Multiplicative.toAdd γ) = M₂.1 ^ Multiplicative.toAdd γ
    rw [map_zpow, MulAut.conj_apply, hconj]

/-- Over any field `k`, for `1 : Multiplicative ℤ →* GL (Fin 2) k`, the fiber-product comparison
map on `Deformation 1` along `ArtinLocalAlg.truncatedPolyCubeToDualNumbers k` is not injective,
refuting `(H_4)`. -/
theorem not_injective_deformationPullbackComparison_trivial (k : Type*) [Field k] :
    ¬ Function.Injective
      (deformationPullbackComparison
        (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k)
        (ArtinLocalAlg.truncatedPolyCubeToDualNumbers k)
        (ArtinLocalAlg.truncatedPolyCubeToDualNumbers k)
        (ArtinLocalAlg.truncatedPolyCubeToDualNumbers_surjective k)) := by
  let ρtriv : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k := 1
  intro hinj
  let A' := ArtinLocalAlg.truncatedPoly k 3
  let f := ArtinLocalAlg.truncatedPolyCubeToDualNumbers k
  let hf := ArtinLocalAlg.truncatedPolyCubeToDualNumbers_surjective k
  let t : A'.obj.left := AdjoinRoot.root (X ^ 3 : k[X])
  have ht : t ∈ maximalIdeal A'.obj.left := ArtinLocalAlg.root_mem_maximalIdeal_truncatedPoly k 3
  have ht2 : t ^ 2 ∈ maximalIdeal A'.obj.left := pow_two t ▸ Ideal.mul_mem_left _ t ht
  let X₁ : Matrix (Fin 2) (Fin 2) A'.obj.left :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then t else 0
  let X₂ : Matrix (Fin 2) (Fin 2) A'.obj.left :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then t else if i = 0 ∧ j = 1 then t ^ 2 else 0
  let M₁ := oneAddMaximal A' X₁ fun i j ↦ by
    simp only [X₁, Matrix.of_apply]; split_ifs <;> [exact ht; exact Ideal.zero_mem _]
  let M₂ := oneAddMaximal A' X₂ fun i j ↦ by
    simp only [X₂, Matrix.of_apply]; split_ifs <;> [exact ht; exact ht2; exact Ideal.zero_mem _]
  let ρ'₁ : FramedLift ρtriv A' := zFramedLiftOfKer M₁
  let ρ'₂ : FramedLift ρtriv A' := zFramedLiftOfKer M₂
  have hft2 : f.hom.left.hom (t ^ 2) = 0 :=
    (ArtinLocalAlg.truncatedPolyCubeToDualNumbers_apply (t ^ 2)).trans
      (ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root_sq k)
  have hmap_eq : FramedLift.map f ρ'₂ = FramedLift.map f ρ'₁ := by
    apply FramedLift.ext; apply MonoidHom.ext; intro γ
    rw [FramedLift.map_hom_apply, FramedLift.map_hom_apply]
    simp only [ρ'₁, ρ'₂, zFramedLiftOfKer_hom_apply, map_zpow]
    suffices hgen : Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom M₂.1 =
        Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom M₁.1 by rw [hgen]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [M₁, M₂, X₁, X₂, Matrix.GeneralLinearGroup.map_apply, hft2]
  let z₁ := (framedPullbackEquiv ρtriv f f hf).symm ⟨(ρ'₁, ρ'₁), rfl⟩
  let z₂ := (framedPullbackEquiv ρtriv f f hf).symm ⟨(ρ'₂, ρ'₁), hmap_eq⟩
  have hz₁_fst : FramedLift.map (ArtinLocalAlg.pullbackFst f f hf) z₁ = ρ'₁ := by simp [z₁]
  have hz₁_snd : FramedLift.map (ArtinLocalAlg.pullbackSnd f f hf) z₁ = ρ'₁ := by simp [z₁]
  have hz₂_fst : FramedLift.map (ArtinLocalAlg.pullbackFst f f hf) z₂ = ρ'₂ := by simp [z₂]
  have hz₂_snd : FramedLift.map (ArtinLocalAlg.pullbackSnd f f hf) z₂ = ρ'₁ := by simp [z₂]
  let u' := oneAddMaximal A' (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -t else 0)
    fun i j ↦ by
      simp only [Matrix.of_apply]
      split_ifs <;> [exact Submodule.neg_mem _ ht; exact Ideal.zero_mem _]
  have hu'conj : u' • ρ'₁ = ρ'₂ := by
    rw [smul_zFramedLiftOfKer_iff, val_coe_oneAddMaximal, val_coe_oneAddMaximal,
      val_coe_oneAddMaximal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X₁, X₂, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hcomp_eq : deformationPullbackComparison ρtriv f f hf (Deformation.mk z₁) =
      deformationPullbackComparison ρtriv f f hf (Deformation.mk z₂) :=
    Subtype.ext <| Prod.ext
      (by simp only [deformationPullbackComparison_fst, Deformation.map_mk, hz₁_fst, hz₂_fst,
            Deformation.mk_eq_mk_iff, areStrictlyEquivalent_iff]; exact ⟨u', hu'conj⟩)
      (by simp [hz₁_snd, hz₂_snd])
  obtain ⟨u, hu⟩ := areStrictlyEquivalent_iff.mp (Deformation.mk_eq_mk_iff.mp (hinj hcomp_eq))
  let u₁ := mapKerAugmentationGL (ArtinLocalAlg.pullbackFst f f hf) u
  let u₂ := mapKerAugmentationGL (ArtinLocalAlg.pullbackSnd f f hf) u
  have hu₁ : u₁ • ρ'₁ = ρ'₂ := by
    have h := congrArg (FramedLift.map (ArtinLocalAlg.pullbackFst f f hf)) hu
    rwa [FramedLift.map_smul, hz₁_fst, hz₂_fst] at h
  have hu₂ : u₂ • ρ'₁ = ρ'₁ := by
    have h := congrArg (FramedLift.map (ArtinLocalAlg.pullbackSnd f f hf)) hu
    rwa [FramedLift.map_smul, hz₁_snd, hz₂_snd] at h
  let U₁ : Matrix (Fin 2) (Fin 2) A'.obj.left := (u₁.1 : Matrix (Fin 2) (Fin 2) A'.obj.left)
  let U₂ : Matrix (Fin 2) (Fin 2) A'.obj.left := (u₂.1 : Matrix (Fin 2) (Fin 2) A'.obj.left)
  have htu₂ : t * U₂ 0 1 = 0 := by
    have hmul : U₂ * (M₁.1 : Matrix (Fin 2) (Fin 2) A'.obj.left) =
        (M₁.1 : Matrix (Fin 2) (Fin 2) A'.obj.left) * U₂ :=
      (smul_zFramedLiftOfKer_iff u₂ M₁ M₁).mp hu₂
    rw [val_coe_oneAddMaximal] at hmul
    have h01 := congrFun (congrFun hmul 0) 1
    simp only [X₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false,
      add_zero, zero_add, mul_zero, zero_mul, mul_one] at h01
    linear_combination -h01
  have hfu₁ : ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k (U₁ 0 1) = 0 := by
    have hpull : mapKerAugmentationGL f u₁ = mapKerAugmentationGL f u₂ := by
      simp only [u₁, u₂, ← MonoidHom.comp_apply, ← mapKerAugmentationGL_comp,
        ArtinLocalAlg.pullback_condition]
    have h01 := congrArg (fun w : kerAugmentationGL (Fin 2) _ ↦ w.1 0 1) hpull
    simp only [coe_mapKerAugmentationGL_apply, Matrix.GeneralLinearGroup.map_apply] at h01
    have h01' : ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k (U₁ 0 1) =
        ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k (U₂ 0 1) :=
      (ArtinLocalAlg.truncatedPolyCubeToDualNumbers_apply (U₁ 0 1)).symm.trans
        (h01.trans (ArtinLocalAlg.truncatedPolyCubeToDualNumbers_apply (U₂ 0 1)))
    exact h01'.trans
      (ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_eq_zero_of_root_mul_eq_zero (k := k) htu₂)
  let u₁₀₁ : AdjoinRoot (X ^ 3 : k[X]) := U₁ 0 1
  obtain ⟨c, hc⟩ :=
    (ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_eq_zero_iff (x := u₁₀₁)).mp hfu₁
  have htu₁ : t * U₁ 0 1 = 0 := by
    have htu₁' : AdjoinRoot.root (X ^ 3 : k[X]) * u₁₀₁ = 0 := by
      rw [hc]
      have hring : AdjoinRoot.root (X ^ 3 : k[X]) *
          (AdjoinRoot.of _ c * AdjoinRoot.root (X ^ 3 : k[X]) ^ 2) =
          AdjoinRoot.of _ c * AdjoinRoot.root (X ^ 3 : k[X]) ^ 3 := by ring
      rw [hring, ArtinLocalAlg.adjoinRoot_X_cube_root_pow_three k, mul_zero]
    exact htu₁'
  have ht2u₁ : t ^ 2 * U₁ 1 1 = 0 := by
    have hmul : U₁ * (M₁.1 : Matrix (Fin 2) (Fin 2) A'.obj.left) =
        (M₂.1 : Matrix (Fin 2) (Fin 2) A'.obj.left) * U₁ :=
      (smul_zFramedLiftOfKer_iff u₁ M₁ M₂).mp hu₁
    rw [val_coe_oneAddMaximal, val_coe_oneAddMaximal] at hmul
    have h01 := congrFun (congrFun hmul 0) 1
    simp only [X₁, X₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false,
      add_zero, zero_add, mul_zero, mul_one] at h01
    linear_combination -h01 - htu₁
  have hm₁₁ : U₁ 1 1 - 1 ∈ maximalIdeal A'.obj.left := by
    have h := (mem_kerAugmentationGL_iff (u := u₁.1)).mp u₁.2 1 1
    rwa [Matrix.one_apply_eq] at h
  have haug₁₁ : A'.augmentation (U₁ 1 1 - 1) = 0 := A'.augmentation_eq_zero_iff.mpr hm₁₁
  have hm₁₁_mul : (U₁ 1 1 - 1) * t ^ 2 = 0 :=
    ArtinLocalAlg.adjoinRoot_X_cube_aug_zero_mul_root_sq (m := U₁ 1 1 - 1) haug₁₁
  have htsq0 : t ^ 2 = 0 := by linear_combination ht2u₁ - hm₁₁_mul
  exact ArtinLocalAlg.adjoinRoot_X_cube_root_sq_ne_zero k htsq0

end Witnesses

end GaloisDeformation
