module

public import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Projective Serre Finiteness and Serre Vanishing (under standard Lean axioms)

This module establishes pure-proofs under standard Lean axioms (using only `{propext,
Classical.choice, Quot.sound}`) of
Serre's Theorem A, Serre finiteness, and Serre vanishing on projective schemes over Noetherian
commutative rings:

1. **Serre's Theorem A on `Proj 𝒜`**: for any graded ring `𝒜` covered by finitely many degree-1
   standard opens `D₊(xᵢ)` and any quasi-coherent module `F` with finitely generated sections over
   each `D₊(xᵢ)` (in particular any coherent `F`), there exist `a s : ℕ` and an epimorphism
   `⨁ (fun _ : Fin s ↦ 𝒪(-a)) ↠ F`.
2. **Serre finiteness and Serre vanishing on `Proj (Sym_R M)`**: for a Noetherian ring `R` and a
   nonempty finite basis `b : Module.Basis κ R M`, every coherent module `F` satisfies
   `Module.Finite R (Cohomology F q)` for all `q : ℕ` and
   `∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ q > 0, Subsingleton (Cohomology (F ⊗ 𝒪(m)) q)`.
3. **Closed subschemes of `ℙⁿ_R` and proper schemes with an ample line bundle**: pushing forward
   along closed immersions and passing to a very ample power via Serre–Grothendieck gives (Lean with
   standard axioms)
   Serre finiteness on closed subschemes of `ℙⁿ_R` and (under standard Lean axioms) Serre vanishing
   for every proper
   scheme over a Noetherian ring `R` with an ample invertible sheaf `L`.

## Main declarations

* `AlgebraicGeometry.Proj.exists_epi_biproduct_twistingSheaf`
* `AlgebraicGeometry.moduleFinite_cohomology_projSymmetricAlgebra_of_isCoherent`
* `AlgebraicGeometry.serre_vanishing_projSymmetricAlgebra_of_isCoherent`
* `AlgebraicGeometry.moduleFinite_cohomology_of_isClosedImmersion_projectiveSpace`
* `AlgebraicGeometry.serre_vanishing_of_isClosedImmersion_projectiveSpace`
* `AlgebraicGeometry.serre_vanishing_of_isProper_isAmple`
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

namespace AlgebraicGeometry

/-! ### 1. Serre's Theorem A on `Proj 𝒜` -/

section ProjSerreA

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- The ratio section `x / y ∈ Γ(Proj 𝒜, D₊(y))` for degree-one elements `x, y ∈ 𝒜 1`. -/
private noncomputable def ratioSection (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    Γ(Proj 𝒜, Proj.basicOpen 𝒜 y) :=
  Proj.awayToSection 𝒜 y (HomogeneousLocalization.Away.mk 𝒜 hy 1 x (by simpa using hx))

private lemma basicOpen_ratioSection (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    (Proj 𝒜).basicOpen (ratioSection x y hx hy) =
      Proj.basicOpen 𝒜 y ⊓ Proj.basicOpen 𝒜 x := by
  rw [ratioSection, Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]

private lemma val_ratioSection_apply (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1)
    (p : Proj.basicOpen 𝒜 y) :
    ((ratioSection x y hx hy).1 p).val =
      Localization.mk x ⟨y, fun h ↦ p.2 (by simpa using h)⟩ := by
  simpa [ratioSection] using Proj.val_awayToSection_mk_apply hy 1 x (by simpa using hx) p

private lemma ratioSection_self (x : A) (hx : x ∈ 𝒜 1) :
    ratioSection x x hx hx = 1 := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let _ := p.1.isPrime
  have h1 : ((ratioSection x x hx hx).1 p).val =
      Localization.mk x ⟨x, fun h ↦ p.2 (by simpa using h)⟩ :=
    val_ratioSection_apply x x hx hx p
  exact h1.trans ((Localization.mk_self ⟨x, fun h ↦ p.2 (by simpa using h)⟩).trans
    (HomogeneousLocalization.val_one (𝒜 := 𝒜)
      (x := p.1.asHomogeneousIdeal.toIdeal.primeCompl)).symm)

private lemma res_ratioSection_mul (x y z : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (hz : z ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUy : U ≤ Proj.basicOpen 𝒜 y) (hUz : U ≤ Proj.basicOpen 𝒜 z) :
    (Proj 𝒜).presheaf.map (homOfLE hUy).op (ratioSection x y hx hy) *
      (Proj 𝒜).presheaf.map (homOfLE hUz).op (ratioSection y z hy hz) =
    (Proj 𝒜).presheaf.map (homOfLE hUz).op (ratioSection x z hx hz) := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  have hlhs : ((((Proj 𝒜).presheaf.map (homOfLE hUy).op (ratioSection x y hx hy) *
      (Proj 𝒜).presheaf.map (homOfLE hUz).op (ratioSection y z hy hz)).1 p)).val =
      ((ratioSection x y hx hy).1 ⟨p.1, hUy p.2⟩).val *
        ((ratioSection y z hy hz).1 ⟨p.1, hUz p.2⟩).val :=
    HomogeneousLocalization.val_mul _ _
  have hrhs : ((((Proj 𝒜).presheaf.map (homOfLE hUz).op (ratioSection x z hx hz)).1 p)).val =
      ((ratioSection x z hx hz).1 ⟨p.1, hUz p.2⟩).val := rfl
  erw [hlhs, hrhs, val_ratioSection_apply, val_ratioSection_apply, val_ratioSection_apply,
    Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change z * (x * y) = (y * z) * x
  ring

private lemma res_ratioSection_pow_smul_chartGenerator (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1)
    (a : ℕ) {U : (Proj 𝒜).Opens} (hUx : U ≤ Proj.basicOpen 𝒜 x) (hUy : U ≤ Proj.basicOpen 𝒜 y) :
    ((Proj 𝒜).presheaf.map (homOfLE hUy).op (ratioSection x y hx hy) ^ a) •
      Proj.twistingSheaf.chartGenerator (-(a : ℤ)) x hx U hUx =
    Proj.twistingSheaf.chartGenerator (-(a : ℤ)) y hy U hUy := by
  apply Proj.twistingSheaf.ext
  intro p
  let _ := p.1.isPrime
  erw [Proj.twistingSheaf.smul_apply]
  have hpow : ((((Proj 𝒜).presheaf.map (homOfLE hUy).op (ratioSection x y hx hy) ^ a).1 p)).val =
      ((ratioSection x y hx hy).1 ⟨p.1, hUy p.2⟩).val ^ a :=
    HomogeneousLocalization.val_pow _ a
  erw [hpow, val_ratioSection_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply, Localization.mk_pow, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  have hneg : (-(-(a : ℤ))).toNat = a := by omega
  have hpos : (-(a : ℤ)).toNat = 0 := by omega
  change y ^ (-(-(a : ℤ))).toNat * (x ^ a * x ^ (-(a : ℤ)).toNat) =
    (y ^ a * x ^ (-(-(a : ℤ))).toNat) * y ^ (-(a : ℤ)).toNat
  rw [hneg, hpos]
  ring

/-- Global multiplication morphism `𝒪(m) ⟶ 𝒪(n)` induced by `x^k` for `x ∈ 𝒜 1` and `k + m = n`. -/
private noncomputable def twistingSheafMulPowHom (x : A) (hx : x ∈ 𝒜 1) {m n : ℤ} (k : ℕ)
    (h : (k : ℤ) + m = n) :
    Proj.twistingSheaf 𝒜 m ⟶ Proj.twistingSheaf 𝒜 n where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        (X := (Proj.twistingSheaf 𝒜 m).val.obj U) (Y := (Proj.twistingSheaf 𝒜 n).val.obj U)
        { toFun := fun s ↦
            ⟨(Proj.toTwistingSheaf 𝒜 rfl U.unop
                ⟨x ^ k, by simpa using SetLike.pow_mem_graded k hx⟩).1 * s.1, by
              rw [← h]
              exact ProjectiveSpectrum.TwistingSheaf.isLocallyFraction_mul
                (Proj.toTwistingSheaf 𝒜 rfl U.unop
                  ⟨x ^ k, by simpa using SetLike.pow_mem_graded k hx⟩).2 s.2⟩
          map_add' := fun s₁ s₂ ↦ Proj.twistingSheaf.ext fun p ↦ by
            let _ := p.1.isPrime
            exact mul_add
              (R := Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
              ((Proj.toTwistingSheaf 𝒜 rfl U.unop
                ⟨x ^ k, by simpa using SetLike.pow_mem_graded k hx⟩).1 p)
              (s₁.1 p) (s₂.1 p)
          map_smul' := fun r s ↦ Proj.twistingSheaf.ext fun p ↦ by
            let _ := p.1.isPrime
            rw [RingHom.id_apply]
            exact mul_left_comm
              (G := Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
              ((Proj.toTwistingSheaf 𝒜 rfl U.unop
                ⟨x ^ k, by simpa using SetLike.pow_mem_graded k hx⟩).1 p)
              (r.1 p).val (s.1 p) }
      naturality := fun _ ↦ by
        ext s
        exact Proj.twistingSheaf.ext fun _ ↦ rfl }

private lemma twistingSheafMulPowHom_app_chartGenerator (x : A) (hx : x ∈ 𝒜 1)
    {a a₀ : ℕ} (hle : a₀ ≤ a) :
    (twistingSheafMulPowHom x hx (a - a₀)
        (by omega : ((a - a₀ : ℕ) : ℤ) + -(a : ℤ) = -(a₀ : ℤ))).app
      (Proj.basicOpen 𝒜 x)
      (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) x hx (Proj.basicOpen 𝒜 x) le_rfl) =
    Proj.twistingSheaf.chartGenerator (-(a₀ : ℤ)) x hx (Proj.basicOpen 𝒜 x) le_rfl := by
  apply Proj.twistingSheaf.ext
  intro p
  let _ := p.1.isPrime
  change ((Proj.toTwistingSheaf 𝒜 rfl (Proj.basicOpen 𝒜 x)
      ⟨x ^ (a - a₀), by simpa using SetLike.pow_mem_graded (a - a₀) hx⟩).1 p) *
    (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) x hx (Proj.basicOpen 𝒜 x) le_rfl).1 p =
    (Proj.twistingSheaf.chartGenerator (-(a₀ : ℤ)) x hx (Proj.basicOpen 𝒜 x) le_rfl).1 p
  erw [Proj.toTwistingSheaf_apply_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  have h1 : (-(-(a : ℤ))).toNat = a := by omega
  have h2 : (-(a : ℤ)).toNat = 0 := by omega
  have h3 : (-(a₀ : ℤ)).toNat = 0 := by omega
  have h4 : (-(-(a₀ : ℤ))).toNat = a₀ := by omega
  change x ^ (-(-(a₀ : ℤ))).toNat * (x ^ (a - a₀) * x ^ (-(a : ℤ)).toNat) =
    (1 * x ^ (-(-(a : ℤ))).toNat) * x ^ (-(a₀ : ℤ)).toNat
  rw [h1, h2, h3, h4, pow_zero, mul_one, one_mul, mul_one, ← pow_add, Nat.add_sub_of_le hle]

/-- Local chart coordinate of a section `s ∈ Γ(𝒪(-a), W)` on `W ⊓ D₊(x j)`. -/
private noncomputable def chartCoord (x : A) (hx : x ∈ 𝒜 1) (a : ℕ)
    (W : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 (-(a : ℤ)), W)) :
    Γ(Proj 𝒜, W ⊓ Proj.basicOpen 𝒜 x) :=
  (Proj.twistingSheaf.chartSectionsLinearEquiv (-(a : ℤ)) x hx
    (W ⊓ Proj.basicOpen 𝒜 x) inf_le_right).symm
    ((Proj.twistingSheaf 𝒜 (-(a : ℤ))).presheaf.map (homOfLE inf_le_left).op s)

private lemma chartCoord_overlap (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (a : ℕ)
    (W : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 (-(a : ℤ)), W)) :
    (Proj 𝒜).presheaf.map
        (homOfLE (inf_le_right :
          (W ⊓ Proj.basicOpen 𝒜 x) ⊓ (W ⊓ Proj.basicOpen 𝒜 y) ≤ W ⊓ Proj.basicOpen 𝒜 y)).op
        (chartCoord y hy a W s) =
      (Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left :
            (W ⊓ Proj.basicOpen 𝒜 x) ⊓ (W ⊓ Proj.basicOpen 𝒜 y) ≤ W ⊓ Proj.basicOpen 𝒜 x)).op
          (chartCoord x hx a W s) *
        ((Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left.trans inf_le_right :
            (W ⊓ Proj.basicOpen 𝒜 x) ⊓ (W ⊓ Proj.basicOpen 𝒜 y) ≤ Proj.basicOpen 𝒜 x)).op
          (ratioSection y x hy hx) ^ a) := by
  let U₁ := Proj.basicOpen 𝒜 x
  let U₂ := Proj.basicOpen 𝒜 y
  let V : (Proj 𝒜).Opens := (W ⊓ U₁) ⊓ (W ⊓ U₂)
  have hV₂ : V ≤ U₂ := inf_le_right.trans inf_le_right
  have hV₁ : V ≤ U₁ := inf_le_left.trans inf_le_right
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv (-(a : ℤ)) y hy V hV₂).injective
  rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
    Proj.twistingSheaf.chartSectionsLinearEquiv_apply, mul_smul,
    res_ratioSection_pow_smul_chartGenerator y x hy hx a hV₂ hV₁]
  have h₂ : (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : V ≤ W ⊓ U₂)).op
      (chartCoord y hy a W s) •
      Proj.twistingSheaf.chartGenerator (-(a : ℤ)) y hy V hV₂ =
      (Proj.twistingSheaf 𝒜 (-(a : ℤ))).presheaf.map
        (homOfLE (inf_le_right.trans inf_le_left : V ≤ W)).op s := by
    have h1 := Proj.twistingSheaf.res_chartSectionsLinearEquiv (-(a : ℤ)) y hy
      (W ⊓ U₂) inf_le_right (homOfLE (inf_le_right : V ≤ W ⊓ U₂)) (chartCoord y hy a W s)
    rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
      Proj.twistingSheaf.chartSectionsLinearEquiv_apply] at h1
    rw [← h1]
    dsimp [chartCoord]
    rw [← Proj.twistingSheaf.chartSectionsLinearEquiv_apply, LinearEquiv.apply_symm_apply,
      ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
  have h₁ : (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : V ≤ W ⊓ U₁)).op
      (chartCoord x hx a W s) •
      Proj.twistingSheaf.chartGenerator (-(a : ℤ)) x hx V hV₁ =
      (Proj.twistingSheaf 𝒜 (-(a : ℤ))).presheaf.map
        (homOfLE (inf_le_left.trans inf_le_left : V ≤ W)).op s := by
    have h1 := Proj.twistingSheaf.res_chartSectionsLinearEquiv (-(a : ℤ)) x hx
      (W ⊓ U₁) inf_le_right (homOfLE (inf_le_left : V ≤ W ⊓ U₁)) (chartCoord x hx a W s)
    rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
      Proj.twistingSheaf.chartSectionsLinearEquiv_apply] at h1
    rw [← h1]
    dsimp [chartCoord]
    rw [← Proj.twistingSheaf.chartSectionsLinearEquiv_apply, LinearEquiv.apply_symm_apply,
      ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
  rw [h₂, h₁]

private lemma glueTwistingLocCompat {ι : Type*}
    (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (F : (Proj 𝒜).Modules) (a : ℕ)
    (z : ∀ j, Γ(F, Proj.basicOpen 𝒜 (x j)))
    (hcompat : ∀ j l,
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op (z j) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op
        (ratioSection (x l) (x j) (hx l) (hx j)) ^ a) •
      F.presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x l))).op (z l))
    (W : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 (-(a : ℤ)), W)) :
    TopCat.Presheaf.IsCompatible F.presheaf (fun j ↦ W ⊓ Proj.basicOpen 𝒜 (x j))
      (fun j ↦ chartCoord (x j) (hx j) a W s • F.presheaf.map (homOfLE inf_le_right).op (z j)) := by
  intro j l
  let U : ι → (Proj 𝒜).Opens := fun i ↦ Proj.basicOpen 𝒜 (x i)
  let V : (Proj 𝒜).Opens := (W ⊓ U j) ⊓ (W ⊓ U l)
  change F.presheaf.map (homOfLE (inf_le_left : V ≤ W ⊓ U j)).op
      (chartCoord (x j) (hx j) a W s • F.presheaf.map (homOfLE inf_le_right).op (z j)) =
    F.presheaf.map (homOfLE (inf_le_right : V ≤ W ⊓ U l)).op
      (chartCoord (x l) (hx l) a W s • F.presheaf.map (homOfLE inf_le_right).op (z l))
  rw [F.map_smul, F.map_smul, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
    ← op_comp, ← op_comp, homOfLE_comp, homOfLE_comp]
  have hVjl : V ≤ U j ⊓ U l :=
    le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  have hcz := congrArg (F.presheaf.map (homOfLE hVjl).op) (hcompat j l)
  simp only [F.map_smul, map_pow, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at hcz
  rw [hcz, chartCoord_overlap (x j) (x l) (hx j) (hx l) a W s, mul_smul]

private noncomputable def glueTwistingApp {ι : Type*}
    (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1) (hcov : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤)
    (F : (Proj 𝒜).Modules) (a : ℕ)
    (z : ∀ j, Γ(F, Proj.basicOpen 𝒜 (x j)))
    (hcompat : ∀ j l,
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op (z j) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op
        (ratioSection (x l) (x j) (hx l) (hx j)) ^ a) •
      F.presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x l))).op (z l))
    (W : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 (-(a : ℤ)), W)) : Γ(F, W) :=
  (TopCat.Sheaf.existsUnique_gluing' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat _)
    (fun j ↦ W ⊓ Proj.basicOpen 𝒜 (x j)) W (fun _ ↦ homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, hcov, inf_top_eq])
    (fun j ↦ chartCoord (x j) (hx j) a W s • F.presheaf.map (homOfLE inf_le_right).op (z j))
    (glueTwistingLocCompat x hx F a z hcompat W s)).choose

private lemma glueTwistingApp_res {ι : Type*}
    (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1) (hcov : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤)
    (F : (Proj 𝒜).Modules) (a : ℕ)
    (z : ∀ j, Γ(F, Proj.basicOpen 𝒜 (x j)))
    (hcompat : ∀ j l,
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op (z j) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op
        (ratioSection (x l) (x j) (hx l) (hx j)) ^ a) •
      F.presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x l))).op (z l))
    (W : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 (-(a : ℤ)), W)) (j : ι) :
    F.presheaf.map (homOfLE (inf_le_left : W ⊓ Proj.basicOpen 𝒜 (x j) ≤ W)).op
        (glueTwistingApp x hx hcov F a z hcompat W s) =
      chartCoord (x j) (hx j) a W s • F.presheaf.map (homOfLE inf_le_right).op (z j) :=
  (TopCat.Sheaf.existsUnique_gluing' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat _)
    (fun j ↦ W ⊓ Proj.basicOpen 𝒜 (x j)) W (fun _ ↦ homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, hcov, inf_top_eq])
    (fun j ↦ chartCoord (x j) (hx j) a W s • F.presheaf.map (homOfLE inf_le_right).op (z j))
    (glueTwistingLocCompat x hx F a z hcompat W s)).choose_spec.1 j

private noncomputable def glueTwistingLinearMap {ι : Type*}
    (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1) (hcov : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤)
    (F : (Proj 𝒜).Modules) (a : ℕ)
    (z : ∀ j, Γ(F, Proj.basicOpen 𝒜 (x j)))
    (hcompat : ∀ j l,
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op (z j) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op
        (ratioSection (x l) (x j) (hx l) (hx j)) ^ a) •
      F.presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x l))).op (z l))
    (W : (Proj 𝒜).Opens) :
    Γ(Proj.twistingSheaf 𝒜 (-(a : ℤ)), W) →ₗ[Γ(Proj 𝒜, W)] Γ(F, W) where
  toFun := glueTwistingApp x hx hcov F a z hcompat W
  map_add' s₁ s₂ := TopCat.Sheaf.eq_of_locally_eq'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat _)
    (fun j ↦ W ⊓ Proj.basicOpen 𝒜 (x j)) W (fun _ ↦ homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, hcov, inf_top_eq]) _ _ fun j ↦ by
      rw [map_add, glueTwistingApp_res, glueTwistingApp_res, glueTwistingApp_res]
      dsimp [chartCoord]
      rw [map_add, map_add, add_smul]
  map_smul' r s := TopCat.Sheaf.eq_of_locally_eq'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat _)
    (fun j ↦ W ⊓ Proj.basicOpen 𝒜 (x j)) W (fun _ ↦ homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, hcov, inf_top_eq]) _ _ fun j ↦ by
      rw [RingHom.id_apply, F.map_smul, glueTwistingApp_res, glueTwistingApp_res]
      dsimp [chartCoord]
      rw [Scheme.Modules.map_smul, map_smul, smul_assoc]

/-- Given compatible sections `z j : Γ(F, D₊(x j))` transforming by `(x l / x j)^a` on overlaps,
glue them into a global morphism `𝒪(-a) ⟶ F`. -/
private noncomputable def glueTwistingHom {ι : Type*}
    (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1) (hcov : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤)
    (F : (Proj 𝒜).Modules) (a : ℕ)
    (z : ∀ j, Γ(F, Proj.basicOpen 𝒜 (x j)))
    (hcompat : ∀ j l,
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op (z j) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op
        (ratioSection (x l) (x j) (hx l) (hx j)) ^ a) •
      F.presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x l))).op (z l)) :
    Proj.twistingSheaf 𝒜 (-(a : ℤ)) ⟶ F where
  val :=
    { app := fun W ↦ ModuleCat.ofHom
        (X := (Proj.twistingSheaf 𝒜 (-(a : ℤ))).val.obj W) (Y := F.val.obj W)
        (glueTwistingLinearMap x hx hcov F a z hcompat W.unop)
      naturality := fun {W₁ W₂} i ↦ by
        ext s
        let s' : Γ(Proj.twistingSheaf 𝒜 (-(a : ℤ)), W₁.unop) := s
        refine TopCat.Sheaf.eq_of_locally_eq'
          (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat _)
          (fun j ↦ W₂.unop ⊓ Proj.basicOpen 𝒜 (x j)) W₂.unop (fun _ ↦ homOfLE inf_le_left)
          (by rw [← inf_iSup_eq, hcov, inf_top_eq]) _ _ fun j ↦ ?_
        have hle : W₂.unop ⊓ Proj.basicOpen 𝒜 (x j) ≤ W₁.unop ⊓ Proj.basicOpen 𝒜 (x j) :=
          inf_le_inf_right _ i.unop.le
        change F.presheaf.map (homOfLE inf_le_left).op
            (glueTwistingApp x hx hcov F a z hcompat W₂.unop
              ((Proj.twistingSheaf 𝒜 (-(a : ℤ))).presheaf.map i s')) =
          F.presheaf.map (homOfLE inf_le_left).op
            (F.presheaf.map i (glueTwistingApp x hx hcov F a z hcompat W₁.unop s'))
        rw [glueTwistingApp_res, ← Functor.map_comp_apply,
          show i ≫ (homOfLE inf_le_left).op = (homOfLE inf_le_left).op ≫ (homOfLE hle).op from rfl,
          Functor.map_comp_apply, glueTwistingApp_res, F.map_smul,
          ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
        congr 1
        apply (Proj.twistingSheaf.chartSectionsLinearEquiv (-(a : ℤ)) (x j) (hx j)
          (W₂.unop ⊓ Proj.basicOpen 𝒜 (x j)) inf_le_right).injective
        rw [← Proj.twistingSheaf.res_chartSectionsLinearEquiv (-(a : ℤ)) (x j) (hx j)
          (W₁.unop ⊓ Proj.basicOpen 𝒜 (x j)) inf_le_right (homOfLE hle)]
        dsimp [chartCoord]
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
        rfl }

private lemma glueTwistingHom_app_chartGenerator {ι : Type*}
    (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1) (hcov : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤)
    (F : (Proj 𝒜).Modules) (a : ℕ)
    (z : ∀ j, Γ(F, Proj.basicOpen 𝒜 (x j)))
    (hcompat : ∀ j l,
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op (z j) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x j))).op
        (ratioSection (x l) (x j) (hx l) (hx j)) ^ a) •
      F.presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x l) ≤ Proj.basicOpen 𝒜 (x l))).op (z l))
    (i : ι) :
    (glueTwistingHom x hx hcov F a z hcompat).app (Proj.basicOpen 𝒜 (x i))
      (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) (x i) (hx i)
        (Proj.basicOpen 𝒜 (x i)) le_rfl) = z i := by
  let U : ι → (Proj 𝒜).Opens := fun j ↦ Proj.basicOpen 𝒜 (x j)
  have hWcov : U i ≤ ⨆ j, U i ⊓ U j := by rw [← inf_iSup_eq, hcov, inf_top_eq]
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat _)
    (fun j ↦ U i ⊓ U j) (U i) (fun _ ↦ homOfLE inf_le_left) hWcov _ _ fun j ↦ ?_
  change F.presheaf.map (homOfLE inf_le_left).op
      (glueTwistingApp x hx hcov F a z hcompat (U i)
        (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) (x i) (hx i) (U i) le_rfl)) = _
  rw [glueTwistingApp_res, hcompat i j]
  congr 1
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv (-(a : ℤ)) (x j) (hx j) (U i ⊓ U j)
    inf_le_right).injective
  dsimp [chartCoord]
  rw [LinearEquiv.apply_symm_apply, Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
    Proj.twistingSheaf.res_chartGenerator]
  exact (res_ratioSection_pow_smul_chartGenerator (x j) (x i) (hx j) (hx i) a
    (inf_le_right : U i ⊓ U j ≤ U j) (inf_le_left : U i ⊓ U j ≤ U i)).symm

/-- **Section extension on `Proj 𝒜`**: every section `t ∈ Γ(F, D₊(xᵢ))` of a quasi-coherent module
`F` is hit by a global morphism `𝒪(-a) ⟶ F` on the standard chart generator of `𝒪(-a)` over
`D₊(xᵢ)`. -/
theorem Proj.exists_hom_twistingSheaf_app_chartGenerator {ι : Type*} [Finite ι]
    (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1) (hcov : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤)
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent] (i : ι)
    (t : Γ(F, Proj.basicOpen 𝒜 (x i))) :
    ∃ (a : ℕ) (φ : Proj.twistingSheaf 𝒜 (-(a : ℤ)) ⟶ F),
      φ.app (Proj.basicOpen 𝒜 (x i))
        (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) (x i) (hx i)
          (Proj.basicOpen 𝒜 (x i)) le_rfl) = t := by
  classical
  let _ := Fintype.ofFinite ι
  let U : ι → (Proj 𝒜).Opens := fun j ↦ Proj.basicOpen 𝒜 (x j)
  have hUaff (j : ι) : IsAffineOpen (U j) := Proj.isAffineOpen_basicOpen 𝒜 (x j) (hx j) one_pos
  have Hext (j : ι) : ∃ (k : ℕ) (y : Γ(F, U j)),
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op
        (ratioSection (x i) (x j) (hx i) (hx j)) ^ k) •
          F.presheaf.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op t =
        F.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op y :=
    F.exists_pow_smul_eq_map (hUaff j) (ratioSection (x i) (x j) (hx i) (hx j))
      (basicOpen_ratioSection (x i) (x j) (hx i) (hx j)) inf_le_left
      (F.presheaf.map (homOfLE inf_le_right).op t)
  choose k y hy using Hext
  let K : ℕ := Finset.univ.sup k
  let y' (j : ι) : Γ(F, U j) :=
    if hji : j = i then hji ▸ t
    else (ratioSection (x i) (x j) (hx i) (hx j) ^ (K - k j)) • y j
  have hy' (j : ι) :
      F.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (y' j) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op
        (ratioSection (x i) (x j) (hx i) (hx j)) ^ K) •
          F.presheaf.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op t := by
    by_cases hji : j = i
    · subst hji
      simp only [y', ↓reduceDIte, ratioSection_self, map_one, one_pow, one_smul]
    · simp only [y', hji, ↓reduceDIte, F.map_smul, map_pow, ← hy j, smul_smul]
      rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := k) (Finset.mem_univ j))]
  have Hkill (p : ι × ι) : ∃ m : ℕ,
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U p.1 ⊓ U p.2 ≤ U p.1)).op
        (ratioSection (x i) (x p.1) (hx i) (hx p.1)) ^ m) •
      (F.presheaf.map (homOfLE (inf_le_left : U p.1 ⊓ U p.2 ≤ U p.1)).op (y' p.1) -
        ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U p.1 ⊓ U p.2 ≤ U p.1)).op
          (ratioSection (x p.2) (x p.1) (hx p.2) (hx p.1)) ^ K) •
        F.presheaf.map (homOfLE (inf_le_right : U p.1 ⊓ U p.2 ≤ U p.2)).op (y' p.2)) = 0 := by
    let W : (Proj 𝒜).Opens := U p.1 ⊓ U p.2
    have hWcomp : IsCompact (W : Set (Proj 𝒜)) := by
      have hWaff : IsAffineOpen W := by
        rw [show W = (Proj 𝒜).basicOpen (ratioSection (x p.2) (x p.1) (hx p.2) (hx p.1)) from
          (basicOpen_ratioSection (x p.2) (x p.1) (hx p.2) (hx p.1)).symm]
        exact (hUaff p.1).basicOpen _
      exact hWaff.isCompact
    let f : Γ(Proj 𝒜, W) :=
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : W ≤ U p.1)).op
        (ratioSection (x i) (x p.1) (hx i) (hx p.1))
    refine F.exists_pow_smul_eq_zero_of_isCompact hWcomp f _ ?_
    have hbf : (Proj 𝒜).basicOpen f = W ⊓ U i := by
      rw [Scheme.basicOpen_res, basicOpen_ratioSection]
      ext q
      change q ∈ U p.1 ⊓ U p.2 ⊓ (U p.1 ⊓ U i) ↔ q ∈ U p.1 ⊓ U p.2 ⊓ U i
      simp only [Opens.mem_inf]
      tauto
    have hle1 : (Proj 𝒜).basicOpen f ≤ U p.1 ⊓ U i := by
      rw [hbf]; exact inf_le_inf_right _ inf_le_left
    have hle2 : (Proj 𝒜).basicOpen f ≤ U p.2 ⊓ U i := by
      rw [hbf]; exact inf_le_inf_right _ inf_le_right
    have h1 := congrArg (F.presheaf.map (homOfLE hle1).op) (hy' p.1)
    have h2 := congrArg (F.presheaf.map (homOfLE hle2).op) (hy' p.2)
    simp only [F.map_smul, map_pow, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at h1 h2
    simp only [Scheme.Modules.basicOpenRestrict_apply, map_sub, F.map_smul, map_pow,
      ← Functor.map_comp_apply, ← op_comp, homOfLE_comp, sub_eq_zero]
    rw [h1, h2, smul_smul, ← mul_pow, mul_comm,
      res_ratioSection_mul (x i) (x p.2) (x p.1) (hx i) (hx p.2) (hx p.1)
        (hle2.trans inf_le_left) (hle1.trans inf_le_left)]
  choose m hm using Hkill
  let M : ℕ := Finset.univ.sup m
  let z (j : ι) : Γ(F, U j) := (ratioSection (x i) (x j) (hx i) (hx j) ^ M) • y' j
  have hz_compat (j l : ι) :
      F.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (z j) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op
        (ratioSection (x l) (x j) (hx l) (hx j)) ^ (K + M)) •
      F.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (z l) := by
    dsimp [z]
    rw [F.map_smul, F.map_smul, map_pow, map_pow, smul_smul]
    have hmul :
        (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op
          (ratioSection (x l) (x j) (hx l) (hx j)) ^ (K + M) *
        (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op
          (ratioSection (x i) (x l) (hx i) (hx l)) ^ M =
        (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op
          (ratioSection (x i) (x j) (hx i) (hx j)) ^ M *
        (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op
          (ratioSection (x l) (x j) (hx l) (hx j)) ^ K := by
      rw [pow_add, mul_assoc, ← mul_pow, mul_comm _ ((Proj 𝒜).presheaf.map _ _),
        res_ratioSection_mul (x i) (x l) (x j) (hx i) (hx l) (hx j) inf_le_right inf_le_left,
        mul_comm]
    rw [hmul, mul_smul]
    have hkill' :
        ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op
          (ratioSection (x i) (x j) (hx i) (hx j)) ^ M) •
        (F.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (y' j) -
          ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op
            (ratioSection (x l) (x j) (hx l) (hx j)) ^ K) •
          F.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (y' l)) = 0 := by
      have hle : m (j, l) ≤ M := Finset.le_sup (f := m) (Finset.mem_univ (j, l))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hm (j, l), smul_zero]
    rw [smul_sub, sub_eq_zero] at hkill'
    exact hkill'
  refine ⟨K + M, glueTwistingHom x hx hcov F (K + M) z hz_compat, ?_⟩
  rw [glueTwistingHom_app_chartGenerator]
  simp only [z, y', ↓reduceDIte, ratioSection_self, one_pow, one_smul]

/-- Surjectivity on sections over an affine open cover implies epimorphism for morphisms into
quasi-coherent `𝒪_X`-modules. -/
private lemma epi_of_surjective_on_affineCover {X : Scheme.{u}} {M N : X.Modules}
    [N.IsQuasicoherent] (f : M ⟶ N) {ι : Type*} (U : ι → X.Opens)
    (hUaff : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hsurj : ∀ i, Function.Surjective (f.app (U i))) : Epi f := by
  have hloc : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf X).map f) := by
    constructor
    intro W s p hp
    have hp' : p ∈ ⨆ i, U i := hcov.symm ▸ trivial
    obtain ⟨i, hpi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp'
    obtain ⟨g, hgle, hpg⟩ :=
      (hUaff i).exists_basicOpen_le (⟨p, ⟨hp, hpi⟩⟩ : (W ⊓ U i : X.Opens)) hpi
    let V : X.Opens := X.basicOpen g
    have hVW : V ≤ W := hgle.trans inf_le_left
    have hVUi : V ≤ U i := hgle.trans inf_le_right
    obtain ⟨n, y, hy⟩ := N.exists_pow_smul_eq_map (hUaff i) g rfl (X.basicOpen_le g)
      (N.presheaf.map (homOfLE hVW).op s)
    obtain ⟨z, hz⟩ := hsurj i y
    obtain ⟨u, hu⟩ : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g ^ n) :=
      (X.toRingedSpace.isUnit_res_basicOpen g).pow n
    refine ⟨V, homOfLE hVW, ⟨(u⁻¹ : (Γ(X, V))ˣ).1 • M.presheaf.map (homOfLE hVUi).op z, ?_⟩, hpg⟩
    change f.app V ((u⁻¹ : (Γ(X, V))ˣ).1 • M.presheaf.map (homOfLE hVUi).op z) =
      N.presheaf.map (homOfLE hVW).op s
    have hnat : f.app V (M.presheaf.map (homOfLE hVUi).op z) =
        N.presheaf.map (homOfLE hVUi).op (f.app (U i) z) :=
      congrArg (fun φ ↦ φ z) (f.mapPresheaf.naturality (homOfLE hVUi).op)
    rw [Scheme.Modules.Hom.app_smul, hnat, hz, ← hy, ← hu, ← mul_smul]
    simp
  exact (Scheme.Modules.toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- **Serre's Theorem A on `Proj 𝒜`**: for any graded ring `𝒜` covered by finitely many degree-1
basic opens `D₊(xᵢ)` and any quasi-coherent `F` whose sections over each `D₊(xᵢ)` are finitely
generated (in particular any coherent `F`), there exist `a s : ℕ` and an epimorphism
`(⨁ fun _ : Fin s ↦ 𝒪(-a)) ⟶ F`. -/
theorem Proj.exists_epi_biproduct_twistingSheaf {ι : Type*} [Finite ι]
    [HasFiniteBiproducts (Proj 𝒜).Modules]
    (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1) (hcov : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤)
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent]
    (hfin : ∀ i, Module.Finite Γ(Proj 𝒜, Proj.basicOpen 𝒜 (x i))
      Γ(F, Proj.basicOpen 𝒜 (x i))) :
    ∃ (a s : ℕ) (p : (⨁ fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) ⟶ F), Epi p := by
  classical
  let _ := Fintype.ofFinite ι
  have hgen (i : ι) : ∃ (S : Finset Γ(F, Proj.basicOpen 𝒜 (x i))),
      Submodule.span Γ(Proj 𝒜, Proj.basicOpen 𝒜 (x i))
        (S : Set Γ(F, Proj.basicOpen 𝒜 (x i))) = ⊤ :=
    Module.Finite.fg_top (R := Γ(Proj 𝒜, Proj.basicOpen 𝒜 (x i)))
      (M := Γ(F, Proj.basicOpen 𝒜 (x i)))
  choose S hS using hgen
  let idx := Σ i : ι, { t // t ∈ S i }
  have hpair (q : idx) : ∃ (a : ℕ) (φ : Proj.twistingSheaf 𝒜 (-(a : ℤ)) ⟶ F),
      φ.app (Proj.basicOpen 𝒜 (x q.1))
        (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) (x q.1) (hx q.1)
          (Proj.basicOpen 𝒜 (x q.1)) le_rfl) = q.2.1 :=
    Proj.exists_hom_twistingSheaf_app_chartGenerator x hx hcov F q.1 q.2.1
  choose a₀ φ₀ hφ₀ using hpair
  let a : ℕ := Finset.univ.sup a₀
  have ha_le (q : idx) : a₀ q ≤ a := Finset.le_sup (f := a₀) (Finset.mem_univ q)
  let φ (q : idx) : Proj.twistingSheaf 𝒜 (-(a : ℤ)) ⟶ F :=
    twistingSheafMulPowHom (x q.1) (hx q.1) (a - a₀ q)
      (by have := ha_le q; omega : ((a - a₀ q : ℕ) : ℤ) + -(a : ℤ) = -(a₀ q : ℤ)) ≫ φ₀ q
  have hφ_hit (q : idx) :
      (φ q).app (Proj.basicOpen 𝒜 (x q.1))
        (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) (x q.1) (hx q.1)
          (Proj.basicOpen 𝒜 (x q.1)) le_rfl) = q.2.1 := by
    change (φ₀ q).app _ ((twistingSheafMulPowHom (x q.1) (hx q.1) (a - a₀ q)
      (by have := ha_le q; omega : ((a - a₀ q : ℕ) : ℤ) + -(a : ℤ) = -(a₀ q : ℤ))).app _ _) = _
    rw [twistingSheafMulPowHom_app_chartGenerator (x q.1) (hx q.1) (ha_le q), hφ₀ q]
  let e := Fintype.equivFin idx
  let s : ℕ := Fintype.card idx
  let p : (⨁ fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) ⟶ F :=
    biproduct.desc fun j : Fin s ↦ φ (e.symm j)
  refine ⟨a, s, p, epi_of_surjective_on_affineCover p (fun i ↦ Proj.basicOpen 𝒜 (x i))
    (fun i ↦ Proj.isAffineOpen_basicOpen 𝒜 (x i) (hx i) one_pos) hcov fun i y ↦ ?_⟩
  let fi : Γ(⨁ fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ)), Proj.basicOpen 𝒜 (x i)) →ₗ[
      Γ(Proj 𝒜, Proj.basicOpen 𝒜 (x i))] Γ(F, Proj.basicOpen 𝒜 (x i)) :=
    { toFun := p.app (Proj.basicOpen 𝒜 (x i))
      map_add' := map_add _
      map_smul' := fun r s ↦ Scheme.Modules.Hom.app_smul p r s }
  have hmem : y ∈ LinearMap.range fi := by
    have hsub : Submodule.span Γ(Proj 𝒜, Proj.basicOpen 𝒜 (x i))
        (S i : Set Γ(F, Proj.basicOpen 𝒜 (x i))) ≤ LinearMap.range fi := by
      rw [Submodule.span_le]
      intro t ht
      let q : idx := ⟨i, ⟨t, ht⟩⟩
      refine ⟨(biproduct.ι (fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) (e q)).app
          (Proj.basicOpen 𝒜 (x i))
          (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) (x i) (hx i)
            (Proj.basicOpen 𝒜 (x i)) le_rfl), ?_⟩
      change (p.app (Proj.basicOpen 𝒜 (x i)))
        ((biproduct.ι (fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) (e q)).app _ _) = t
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
      have hdesc : biproduct.ι (fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) (e q) ≫ p =
          φ q := by
        simp [p]
      rw [hdesc]
      exact hφ_hit q
    rw [hS i] at hsub
    exact hsub trivial
  exact hmem

end ProjSerreA

/-! ### 2. Serre Finiteness and Serre Vanishing on `Proj (Sym_R M)` -/

section ProjSymmetricAlgebraSerre

private lemma subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma moduleFinite_cohomology_congr (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Module.Finite R (Cohomology M q) ↔ Module.Finite R (Cohomology N q) := by
  let f : Cohomology M q ≃ₗ[R] Cohomology N q :=
    LinearEquiv.ofLinearMap (Scheme.Modules.cohomologyMapBaseLinear R X e.hom q)
      (Scheme.Modules.cohomologyMapBaseLinear R X e.inv q)
      (LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.comp_apply,
          ← Scheme.Modules.cohomologyMapBaseLinear_comp, e.inv_hom_id,
          Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply])
      (LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.comp_apply,
          ← Scheme.Modules.cohomologyMapBaseLinear_comp, e.hom_inv_id,
          Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply])
  exact Module.Finite.equiv_iff f

private lemma moduleFinite_cohomology_X₃_of_shortExact (R : Type u) [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (h₂ : Module.Finite R (Cohomology S.X₂ q))
    (h₁ : Module.Finite R (Cohomology S.X₁ (q + 1))) :
    Module.Finite R (Cohomology S.X₃ q) := by
  let f := Scheme.Modules.cohomologyMapBaseLinear R X S.g q
  let g := Scheme.Modules.cohomologyδBaseLinear R X hS q (q + 1) rfl
  have hex : LinearMap.ker g = LinearMap.range f :=
    (Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS q).linearMap_ker_eq
  have _ : Module.Finite R (Cohomology S.X₂ q) := h₂
  have _ : Module.Finite R (Cohomology S.X₁ (q + 1)) := h₁
  have _ : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict (LinearMap.surjective_rangeRestrict f)
  have _ : Module.Finite R (LinearMap.range g) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range g))
  have _ : Module.Finite R (Cohomology S.X₃ q ⧸ LinearMap.range f) := by
    rw [← hex]
    exact (Module.Finite.equiv_iff g.quotKerEquivRange).mpr inferInstance
  exact Module.Finite.of_submodule_quotient (LinearMap.range f)

private lemma isCoherent_biproduct_const {X : Scheme.{u}} [HasFiniteBiproducts X.Modules]
    (M : X.Modules) (hM : M.IsCoherent) (s : ℕ) :
    (⨁ fun _ : Fin s ↦ M).IsCoherent :=
  (Scheme.Modules.isCoherent X).prop_of_isLimit
    (biproduct.isLimit (fun _ : Fin s ↦ M)) fun _ ↦ hM

private lemma shortExact_kernel_of_epi {X : Scheme.{u}} {E G : X.Modules} (p : E ⟶ G)
    (hp : Epi p) : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)) inferInstance hp

private noncomputable def biproductConstTensorRightIso {X : Scheme.{u}}
    [HasFiniteBiproducts X.Modules] (M₀ N : X.Modules) (s : ℕ) :
    (⨁ fun _ : Fin s ↦ M₀) ⊗ N ≅ ⨁ fun _ : Fin s ↦ (M₀ ⊗ N) :=
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rightDistributor (fun _ : Fin s ↦ M₀) N

private lemma isCoherent_twistingSheaf_projSymmetricAlgebra
    {R M : Type u} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    {κ : Type*} [Finite κ] (b : Module.Basis κ R M) (m : ℤ) :
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m).IsCoherent := by
  have _ : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
  have _ : Module.Finite R M := Module.Finite.of_basis b
  have hLN : IsLocallyNoetherian (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) :=
    LocallyOfFiniteType.isLocallyNoetherian (TauCeti.SymmetricAlgebra.projToSpec R M)
  let Fm : _root_.SheafOfModules
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).ringCatSheaf :=
    Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m
  exact (@Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _ hLN _).mpr
    ⟨inferInstance, inferInstanceAs Fm.IsFiniteType⟩

private lemma finite_cohomology_twistingSheaf_of_nonempty {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {κ : Type*} [Finite κ] [Nonempty κ]
    (b : Module.Basis κ R M) (m : ℤ) (q : ℕ) :
    Module.Finite R
      (Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) q) := by
  classical
  let _ := Fintype.ofFinite κ
  by_cases hnt : Nontrivial κ
  · exact b.finite_cohomology_twistingSheaf m q
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rcases q with _ | q
    · let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
      let k₀ : κ := Classical.arbitrary κ
      let x₀ : SymmetricAlgebra R M := SymmetricAlgebra.ι R M (b k₀)
      have hx₀ : x₀ ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b k₀)
      have htop : Proj.basicOpen 𝒜 x₀ = ⊤ := by
        have hcov := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq
        rw [← hcov]
        exact le_antisymm
          (le_iSup (fun j ↦ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M (b j))) k₀)
          (iSup_le fun j ↦ by rw [Subsingleton.elim j k₀])
      have hsurj : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜)) := by
        intro s
        -- Restrict `s` along the isomorphism `Spec (Away 𝒜 x₀) ≅ D₊(x₀) = ⊤`.
        let U₀ := Proj.basicOpen 𝒜 x₀
        let eIso : U₀.toScheme ≅ Spec (.of (HomogeneousLocalization.Away 𝒜 x₀)) :=
          Proj.basicOpenIsoSpec 𝒜 x₀ hx₀ one_pos
        let a : HomogeneousLocalization.Away 𝒜 x₀ :=
          (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 x₀))).hom
            (eIso.inv.appTop (U₀.ι.appLE ⊤ ⊤ le_top s))
        have ha_eval : ∀ p : (⊤ : (Proj 𝒜).Opens),
            ((Proj.awayToSection 𝒜 x₀ a).1 ⟨p.1, htop.symm.le p.2⟩).val = (s.1 p).val := by
          intro p
          have hsec : Proj.awayToSection 𝒜 x₀ a = (Proj 𝒜).presheaf.map (eqToHom htop).op s := by
            have h1 : (Proj.basicOpenToSpec 𝒜 x₀).appTop =
                (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 x₀ ≫ U₀.topIso.inv :=
              Proj.basicOpenToSpec_app_top 𝒜 x₀
            have hinv : Proj.awayToSection 𝒜 x₀ =
                (Scheme.ΓSpecIso _).inv ≫ eIso.hom.appTop ≫ U₀.topIso.hom := by
              have hhom : eIso.hom = Proj.basicOpenToSpec 𝒜 x₀ :=
                Proj.basicOpenIsoSpec_hom 𝒜 x₀ hx₀ one_pos
              rw [hhom, h1]
              simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
            have happ := congrArg (fun f ↦ f a) hinv
            dsimp [a] at happ
            rw [happ]
            simp only [Iso.hom_inv_id_apply]
            have hcomp : (eIso.inv.appTop ≫ eIso.hom.appTop) = 𝟙 _ := by
              rw [← Scheme.Hom.comp_appTop, eIso.hom_inv_id, Scheme.Hom.id_appTop]
            have hcomp_app := congrArg (fun f ↦ U₀.topIso.hom (f (U₀.ι.appLE ⊤ ⊤ le_top s))) hcomp
            simp only [CommRingCat.comp_apply, CommRingCat.id_apply] at hcomp_app
            rw [hcomp_app]
            rfl
          exact congrArg (fun t : Γ(Proj 𝒜, U₀) ↦ (t.1 ⟨p.1, htop.symm.le p.2⟩).val) hsec
        -- Show `a` lies in the image of `R → Away 𝒜 x₀`.
        have ha_mem : ∃ r : R,
            (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x₀))
              (algebraMap R (𝒜 0) r) = a := by
          obtain ⟨d, hd⟩ := a.den_mem
          by_cases h0 : x₀ ^ d = 0
          · refine ⟨0, HomogeneousLocalization.val_injective _ ?_⟩
            have _ : Subsingleton (Localization (Submonoid.powers x₀)) :=
              IsLocalization.subsingleton (M := Submonoid.powers x₀) ⟨d, h0⟩
            exact Subsingleton.elim _ _
          · let e := SymmetricAlgebra.equivMvPolynomial b
            have hdeg : a.deg = d := by
              have hmem : x₀ ^ d ∈ 𝒜 a.deg := by
                dsimp only at hd
                rw [hd]
                exact a.den_mem_deg
              have hhom : (e (x₀ ^ d)).IsHomogeneous a.deg :=
                (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b a.deg (x₀ ^ d)).mpr hmem
              have heval : e (x₀ ^ d) = (MvPolynomial.X k₀ : MvPolynomial κ R) ^ d := by
                rw [map_pow, SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_basis]
              have hc : (e (x₀ ^ d)).coeff (Finsupp.single k₀ d) = 1 := by
                rw [heval, MvPolynomial.coeff_X_pow]
                simp
              have h10 : (1 : R) ≠ 0 := by
                intro h10
                apply h0
                have h1S : (1 : SymmetricAlgebra R M) = 0 := by
                  rw [← map_one (algebraMap R (SymmetricAlgebra R M)), h10, map_zero]
                rw [← mul_one (x₀ ^ d), h1S, mul_zero]
              have hwt := hhom (by rw [hc]; exact h10)
              simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hwt.symm
            have hnum_hom : (e a.num).IsHomogeneous d :=
              (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b d a.num).mpr
                (by rw [← hdeg]; exact a.num_mem_deg)
            let r : R := (e a.num).coeff (Finsupp.single k₀ d)
            have hnum_eq : a.num = algebraMap R _ r * x₀ ^ d := by
              apply e.injective
              rw [map_mul, map_pow, AlgEquiv.commutes, SymmetricAlgebra.equivMvPolynomial_ι,
                Module.Basis.constr_basis]
              ext c
              by_cases hc : c = Finsupp.single k₀ d
              · subst hc
                simp [r, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
              · have hsum_ne : c.sum (fun _ n ↦ n) ≠ d := by
                  intro hsum_eq
                  apply hc
                  ext j
                  rw [Subsingleton.elim j k₀, Finsupp.single_eq_same]
                  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
                    Finset.sum_eq_single k₀ (fun i _ hi ↦ absurd (Subsingleton.elim i k₀) hi)
                      (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀)] at hsum_eq
                  exact hsum_eq
                have hcoeff0 : (e a.num).coeff c = 0 := by
                  by_contra hnz
                  have hwt := hnum_hom hnz
                  exact hsum_ne (by simpa [Finsupp.weight_apply] using hwt)
                rw [hcoeff0]
                simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, Ne.symm hc]
            refine ⟨r, HomogeneousLocalization.val_injective _ ?_⟩
            rw [HomogeneousLocalization.eq_num_div_den a]
            change Localization.mk (algebraMap R (SymmetricAlgebra R M) r) 1 =
              Localization.mk a.num ⟨a.den, a.den_mem⟩
            apply Localization.mk_eq_mk_iff.mpr
            apply Localization.r_of_eq
            change a.den * algebraMap R _ r = 1 * a.num
            rw [one_mul, hnum_eq, ← hd, mul_comm]
        obtain ⟨r, hr⟩ := ha_mem
        refine ⟨r, Subtype.ext <| funext fun p ↦ HomogeneousLocalization.val_injective _ ?_⟩
        rw [← ha_eval p, ← hr]
        have hbase : ((Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜) r).1 p).val =
            Localization.mk (algebraMap R (SymmetricAlgebra R M) r) 1 := by
          rw [Scheme.Modules.baseRingToGlobalSections_apply]
          change (((TauCeti.SymmetricAlgebra.projToSpec R M).appTop
            ((Scheme.ΓSpecIso (.of R)).inv r)).1 p).val = _
          rw [TauCeti.SymmetricAlgebra.projToSpec_def, Scheme.Hom.comp_appTop]
          have hspec : (Scheme.ΓSpecIso (.of R)).inv ≫
              (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))).appTop =
              CommRingCat.ofHom (algebraMap R (𝒜 0)) ≫ (Scheme.ΓSpecIso _).inv :=
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (𝒜 0)))).symm
          have happ := congrArg (fun f ↦ ((Proj.toSpecZero 𝒜).appTop (f r)).1 p) hspec
          exact (congrArg HomogeneousLocalization.val happ).trans
            (Proj.val_toSpecZero_appTop_apply (algebraMap R (𝒜 0) r) p)
        exact hbase
      let g₀ : Cohomology (Proj.twistingSheaf 𝒜 m) 0 :=
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv R (Proj 𝒜) (Proj.twistingSheaf 𝒜 m)).symm
          (Proj.twistingSheaf.chartGenerator m x₀ hx₀ ⊤ htop.symm.le)
      refine Module.Finite.of_surjective (LinearMap.toSpanSingleton R _ g₀) fun c ↦ ?_
      let s := Scheme.Modules.cohomologyZeroBaseLinearEquiv R (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) c
      let f := (Proj.twistingSheaf.chartSectionsLinearEquiv m x₀ hx₀ ⊤ htop.symm.le).symm s
      obtain ⟨r, hr⟩ := hsurj f
      refine ⟨r, ?_⟩
      apply (Scheme.Modules.cohomologyZeroBaseLinearEquiv R (Proj 𝒜)
        (Proj.twistingSheaf 𝒜 m)).injective
      rw [LinearMap.toSpanSingleton_apply, map_smul, LinearEquiv.apply_symm_apply,
        Scheme.Modules.base_smul_globalSections, hr,
        ← Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
      exact (Proj.twistingSheaf.chartSectionsLinearEquiv m x₀ hx₀ ⊤ htop.symm.le).apply_symm_apply s
    · have _ : Subsingleton (Cohomology (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) (q + 1)) :=
        b.subsingleton_cohomology_proj_of_card_le _ (q + 1) (by
          rw [Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary κ, fun j ↦ Subsingleton.elim j _⟩]
          omega)
      infer_instance

/-- **standard Lean axioms Serre Finiteness on `Proj (Sym_R M)`**: for a Noetherian ring `R`, a
nonempty
finite basis `b : Module.Basis κ R M`, and any coherent module `F`, the cohomology `H^q(Proj, F)`
is a finitely generated `R`-module for every `q : ℕ`. -/
theorem moduleFinite_cohomology_projSymmetricAlgebra_of_isCoherent
    {R M : Type u} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    {κ : Type*} [Finite κ] [Nonempty κ] (b : Module.Basis κ R M)
    (F : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).Modules)
    [F.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology F q) := by
  let _ := Fintype.ofFinite κ
  have _ : HasFiniteBiproducts
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).Modules := .of_hasFiniteProducts
  have haux : ∀ (d : ℕ) (q : ℕ), Fintype.card κ ≤ q + d →
      ∀ (G : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).Modules) [G.IsCoherent],
        Module.Finite R (Cohomology G q) := by
    intro d
    induction d with
    | zero =>
      intro q hq G _
      have _ : Subsingleton (Cohomology G q) :=
        b.subsingleton_cohomology_proj_of_card_le G q (by omega)
      infer_instance
    | succ d ih =>
      intro q hq G hG
      have _ : G.IsQuasicoherent := hG.toIsQuasicoherent
      have hfin_sec (j : κ) : Module.Finite
          Γ(Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M),
            Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
              (SymmetricAlgebra.ι R M (b j)))
          Γ(G, Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
            (SymmetricAlgebra.ι R M (b j))) := by
        have haff := Proj.isAffineOpen_basicOpen
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j))
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b j)) one_pos
        exact (Scheme.Modules.isCoherent_sections_of_isAffineOpen G _ haff).toFinite
      obtain ⟨a, s, p, hp⟩ := Proj.exists_epi_biproduct_twistingSheaf
        (fun j ↦ SymmetricAlgebra.ι R M (b j))
        (fun j ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b j))
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq)
        G hfin_sec
      have hTaCoh := isCoherent_twistingSheaf_projSymmetricAlgebra b (-(a : ℤ))
      have hECoh := isCoherent_biproduct_const
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ)))
        hTaCoh s
      have hS := shortExact_kernel_of_epi p hp
      have hKerCoh : (kernel p).IsCoherent :=
        @Scheme.Modules.instIsCoherentKernel _ _ _ p hECoh hG
      have hFinKer : Module.Finite R (Cohomology (kernel p) (q + 1)) :=
        @ih (q + 1) (by omega) (kernel p) hKerCoh
      have hFinE : Module.Finite R (Cohomology
          (⨁ fun _ : Fin s ↦
            Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ)))
          q) := by
        have hbp := Scheme.Modules.cohomologyBiproductLinearEquiv R
          (fun _ : Fin s ↦
            Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ))) q
        have _ : ∀ _ : Fin s, Module.Finite R (Cohomology
            (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ)))
            q) :=
          fun _ ↦ finite_cohomology_twistingSheaf_of_nonempty b (-(a : ℤ)) q
        exact Module.Finite.equiv hbp.symm
      exact moduleFinite_cohomology_X₃_of_shortExact R hS q hFinE hFinKer
  exact haux (Fintype.card κ) q (by omega) F

/-- **standard Lean axioms Serre Vanishing on `Proj (Sym_R M)`**: for a Noetherian ring `R`, a
nonempty finite
basis `b : Module.Basis κ R M`, and any coherent module `F`, there exists `m₀ : ℤ` such that
`H^q(Proj, F ⊗ 𝒪(m)) = 0` for all `m ≥ m₀` and all `q > 0`. -/
theorem serre_vanishing_projSymmetricAlgebra_of_isCoherent
    {R M : Type u} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    {κ : Type*} [Finite κ] [Nonempty κ] (b : Module.Basis κ R M)
    (F : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).Modules)
    [F.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology
        (F ⊗ Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) q) := by
  let _ := Fintype.ofFinite κ
  have _ : HasFiniteBiproducts
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).Modules := .of_hasFiniteProducts
  have hcovM : ⨆ v : M,
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
        (SymmetricAlgebra.ι R M v) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)
  have haux : ∀ (d : ℕ) (q : ℕ), 0 < q → Fintype.card κ ≤ q + d →
      ∀ (G : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).Modules) [G.IsCoherent],
        ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Subsingleton (Cohomology
          (G ⊗ Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) q) := by
    intro d
    induction d with
    | zero =>
      intro q _ hq G _
      refine ⟨0, fun m _ ↦ ?_⟩
      exact b.subsingleton_cohomology_proj_of_card_le _ q (by omega)
    | succ d ih =>
      intro q hq hqd G hG
      have _ : G.IsQuasicoherent := hG.toIsQuasicoherent
      have hfin_sec (j : κ) : Module.Finite
          Γ(Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M),
            Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
              (SymmetricAlgebra.ι R M (b j)))
          Γ(G, Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
            (SymmetricAlgebra.ι R M (b j))) := by
        have haff := Proj.isAffineOpen_basicOpen
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j))
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b j)) one_pos
        exact (Scheme.Modules.isCoherent_sections_of_isAffineOpen G _ haff).toFinite
      obtain ⟨a, s, p, hp⟩ := Proj.exists_epi_biproduct_twistingSheaf
        (fun j ↦ SymmetricAlgebra.ι R M (b j))
        (fun j ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b j))
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq)
        G hfin_sec
      have hTaCoh := isCoherent_twistingSheaf_projSymmetricAlgebra b (-(a : ℤ))
      have hECoh := isCoherent_biproduct_const
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ)))
        hTaCoh s
      have hS := shortExact_kernel_of_epi p hp
      have hKerCoh : (kernel p).IsCoherent :=
        @Scheme.Modules.instIsCoherentKernel _ _ _ p hECoh hG
      obtain ⟨m₁, hm₁⟩ := @ih (q + 1) (Nat.succ_pos q) (by omega) (kernel p) hKerCoh
      refine ⟨max m₁ ((a : ℤ) + 1), fun m hm ↦ ?_⟩
      let Fm : _root_.SheafOfModules
          (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).ringCatSheaf :=
        Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m
      have hLF : (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m).IsLocallyFree :=
        inferInstanceAs Fm.IsLocallyFree
      have hFT : (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m).IsFiniteType :=
        inferInstanceAs Fm.IsFiniteType
      have hSm := @Scheme.Modules.shortExact_map_tensorRight _
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) hLF hFT _ hS
      have hE : Subsingleton (Cohomology
          ((⨁ fun _ : Fin s ↦
              Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ))) ⊗
            Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) q) := by
        let e1 := biproductConstTensorRightIso
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ)))
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) s
        let e2 := biproduct.mapIso fun _ : Fin s ↦
          Proj.twistingSheafMonoidalIso
            (SymmetricAlgebra.ι R M) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M)
            hcovM (-(a : ℤ)) m
        rw [subsingleton_cohomology_congr (e1 ≪≫ e2) q]
        have hbp := Scheme.Modules.cohomologyBiproductLinearEquiv R
          (fun _ : Fin s ↦
            Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ) + m))
          q
        have _ : ∀ _ : Fin s, Subsingleton (Cohomology
            (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (-(a : ℤ) + m))
            q) :=
          fun _ ↦ b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by omega) hq
        exact hbp.toEquiv.subsingleton_congr.mpr inferInstance
      exact Scheme.Modules.subsingleton_cohomology_X₃ hSm q (q + 1) rfl hE
        (hm₁ m ((le_max_left _ _).trans hm))
  choose mq hmq using fun q : Fin (Fintype.card κ) ↦
    haux (Fintype.card κ) (q.1 + 1) (Nat.succ_pos q.1) (by omega) F
  refine ⟨Finset.univ.sup' ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩ mq, fun m hm q hq ↦ ?_⟩
  rcases lt_or_ge q (Fintype.card κ) with hlt | hge
  · let q' : Fin (Fintype.card κ) := ⟨q - 1, by omega⟩
    have hq' : q'.1 + 1 = q := by dsimp [q']; omega
    have hle : mq q' ≤ m := (Finset.le_sup' mq (Finset.mem_univ q')).trans hm
    simpa only [hq'] using hmq q' m hle
  · exact b.subsingleton_cohomology_proj_of_card_le _ q hge

end ProjSymmetricAlgebraSerre

/-! ### 3. Closed Subschemes of `ℙⁿ_R` and Proper Schemes with an Ample Line Bundle -/

section ProjectiveAndProperSerre

/-- **standard Lean axioms Serre Finiteness for closed subschemes of `ℙⁿ_R`**: over any
Noetherian ring `R`,
for a closed `R`-immersion `i : X ⟶ projectiveSpace R n` and any coherent `𝒪_X`-module `M`,
`H^q(X, M)` is a finitely generated `R`-module for every `q : ℕ`. -/
theorem moduleFinite_cohomology_of_isClosedImmersion_projectiveSpace
    {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (i : X ⟶ projectiveSpace R n) [IsClosedImmersion i] [i.IsOver (Spec (.of R))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  let b := Pi.basisFun R (Fin (n + 1))
  let eIso := projSymmetricAlgebraIsoProjectiveSpace b
  let j : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) :=
    i ≫ eIso.inv
  have _ : IsClosedImmersion j := inferInstance
  have _ : j.IsOver (Spec (.of R)) := inferInstance
  have hLN : IsLocallyNoetherian
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))) := by
    have _ : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 1) → R))
  have hFin : IsFinite j := inferInstance
  have hPushCoh : ((Scheme.Modules.pushforward j).obj M).IsCoherent :=
    @Scheme.Modules.isCoherent_pushforward_of_isFinite _ _ j hFin hLN M ‹_›
  exact (Scheme.Hom.moduleFinite_cohomology_pushforward_iff j R M q).mp
    (@moduleFinite_cohomology_projSymmetricAlgebra_of_isCoherent _ _ _ _ _ _ _ _ _ b
      ((Scheme.Modules.pushforward j).obj M) hPushCoh q)

/-- **standard Lean axioms Serre Vanishing for closed subschemes of `ℙⁿ_R`**: over any
Noetherian ring `R`,
for a closed `R`-immersion `i : X ⟶ projectiveSpace R n` and any coherent `𝒪_X`-module `M`,
there exists `m₀ : ℤ` such that `H^q(X, M ⊗ (i^* 𝒪(1))^{⊗ m}) = 0` for all `m ≥ m₀` and `q > 0`. -/
theorem serre_vanishing_of_isClosedImmersion_projectiveSpace
    {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    {X : Scheme.{u}}
    (i : X ⟶ projectiveSpace R n) [IsClosedImmersion i]
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology
        (M ⊗ (((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).zpow m).obj)
        q) := by
  let b := Pi.basisFun R (Fin (n + 1))
  let eIso := projSymmetricAlgebraIsoProjectiveSpace b
  let j : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) :=
    i ≫ eIso.inv
  have _ : IsClosedImmersion j := inferInstance
  have hLN : IsLocallyNoetherian
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))) := by
    have _ : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 1) → R))
  have hFin : IsFinite j := inferInstance
  have hPushCoh : ((Scheme.Modules.pushforward j).obj M).IsCoherent :=
    @Scheme.Modules.isCoherent_pushforward_of_isFinite _ _ j hFin hLN M ‹_›
  obtain ⟨m₀, hm₀⟩ := @serre_vanishing_projSymmetricAlgebra_of_isCoherent _ _ _ _ _ _ _ _ _ b
    ((Scheme.Modules.pushforward j).obj M) hPushCoh
  have hcovM : ⨆ v : Fin (n + 1) → R,
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))
        (SymmetricAlgebra.ι R (Fin (n + 1) → R) v) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 1) → R) id (by simp)
  refine ⟨m₀, fun m hm q hq ↦ ?_⟩
  let Om : InvertibleSheaf
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) m,
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (Fin (n + 1) → R) m⟩
  let OmFLF : FiniteLocallyFreeSheaf
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))) :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj Om
  have hOm : LineBundleClass.mk Om =
      (LineBundleClass.mk (symTwistingOne R (Fin (n + 1) → R))) ^ m :=
    Proj.lineBundleClass_twistingSheaf_eq_zpow
      (SymmetricAlgebra.ι R (Fin (n + 1) → R))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (n + 1) → R))
      hcovM m
  have hclass :
      LineBundleClass.mk ((InvertibleSheaf.pullback j).obj Om) =
      LineBundleClass.mk
        (((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).zpow m) := by
    rw [InvertibleSheaf.mk_zpow, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_comp i eIso.inv, hOm]
    dsimp only [eIso, b]
    simp only [← LineBundleClass.pullbackHom_apply, map_zpow]
  obtain ⟨ePull⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  let ePullObj : ((FiniteLocallyFreeSheaf.pullback j).obj OmFLF).obj ≅
      (((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).zpow m).obj :=
    eqToIso (by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]
      rfl) ≪≫ ePull
  let eProj : (Scheme.Modules.pushforward j).obj M ⊗ Om.obj ≅
      (Scheme.Modules.pushforward j).obj
        (M ⊗ (((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).zpow m).obj) :=
    β_ ((Scheme.Modules.pushforward j).obj M) Om.obj ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso j OmFLF).app M ≪≫
      (Scheme.Modules.pushforward j).mapIso (β_ _ M ≪≫ whiskerLeftIso M ePullObj)
  have hpush : Subsingleton (Cohomology
      ((Scheme.Modules.pushforward j).obj
        (M ⊗ (((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).zpow m).obj))
      q) :=
    (subsingleton_cohomology_congr eProj q).mp (hm₀ m hm q hq)
  exact (cohomologyPushforwardIso j _ q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp
    hpush

/-- **standard Lean axioms Serre Vanishing for proper schemes with an ample line bundle**: over
any Noetherian
ring `R`, for a proper `R`-scheme `X`, an ample invertible sheaf `L`, and a coherent `𝒪_X`-module
`M`, there exists `m₀ : ℤ` such that `H^q(X, M ⊗ L^{⊗ m}) = 0` for all `m ≥ m₀` and `q > 0`. -/
theorem serre_vanishing_of_isProper_isAmple
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (M ⊗ (L.zpow m).obj) q) := by
  obtain ⟨r, hr, hvr⟩ := hL.exists_forall_ge_npow_isVeryAmple R
  have hVA : (L.npow r).IsVeryAmple R := hvr r le_rfl
  obtain ⟨n, i, hCI, _, ⟨eIso⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion (R := R)).mp hVA
  have hres (j : Fin r) : ∃ m₀ : ℤ, ∀ k : ℤ, m₀ ≤ k → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology ((M ⊗ (L.zpow (j.1 : ℤ)).obj) ⊗ ((L.npow r).zpow k).obj) q) := by
    have hFP : (L.zpow (j.1 : ℤ)).obj.IsFinitePresentation := by
      have _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) (L.zpow (j.1 : ℤ)).obj :=
        (L.zpow (j.1 : ℤ)).property
      let Fj : _root_.SheafOfModules X.ringCatSheaf := (L.zpow (j.1 : ℤ)).obj
      exact inferInstanceAs Fj.IsFinitePresentation
    have hCohTensor : (M ⊗ (L.zpow (j.1 : ℤ)).obj).IsCoherent :=
      @Scheme.Modules.isCoherent_tensorObj_of_left X M (L.zpow (j.1 : ℤ)).obj ‹_› hFP
    obtain ⟨m₀, hm₀⟩ := @serre_vanishing_of_isClosedImmersion_projectiveSpace R _ _ n X i hCI
      (M ⊗ (L.zpow (j.1 : ℤ)).obj) hCohTensor
    refine ⟨m₀, fun k hk q hq ↦ ?_⟩
    have hcl : LineBundleClass.mk ((L.npow r).zpow k) =
        LineBundleClass.mk
          (((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).zpow k) := by
      rw [InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, LineBundleClass.mk_eq_mk_iff.mpr ⟨eIso⟩]
    obtain ⟨ek⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl
    exact (subsingleton_cohomology_congr (whiskerLeftIso _ ek) q).mpr (hm₀ k hk q hq)
  choose mj hmj using hres
  let M₀ : ℤ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ mj
  refine ⟨M₀ * (r : ℤ) + (r : ℤ), fun m hm q hq ↦ ?_⟩
  let j : Fin r := ⟨(m % (r : ℤ)).toNat, by
    have hmod := Int.emod_nonneg m (by omega : (r : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < r)
    omega⟩
  let k : ℤ := m / (r : ℤ)
  have hk_ge : mj j ≤ k := by
    have h1 : M₀ ≤ k := by
      have hdiv := Int.mul_ediv_add_emod m (r : ℤ)
      have hmod_lt := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < r)
      nlinarith
    exact (Finset.le_sup' mj (Finset.mem_univ j)).trans h1
  have hcl : LineBundleClass.mk (L.zpow m) =
      LineBundleClass.mk
        (InvertibleSheaf.tensorProduct (L.zpow (j.1 : ℤ)) ((L.npow r).zpow k)) := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
      InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_npow, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    have hdiv := Int.mul_ediv_add_emod m (r : ℤ)
    have hmod_nn := Int.emod_nonneg m (by omega : (r : ℤ) ≠ 0)
    dsimp [j, k]
    omega
  obtain ⟨eM⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl
  let e : M ⊗ (L.zpow m).obj ≅ (M ⊗ (L.zpow (j.1 : ℤ)).obj) ⊗ ((L.npow r).zpow k).obj :=
    whiskerLeftIso M (eM ≪≫ InvertibleSheaf.tensorProductObjIso _ _) ≪≫ (α_ M _ _).symm
  exact (subsingleton_cohomology_congr e q).mpr (hmj j k hk_ge q hq)

end ProjectiveAndProperSerre

end AlgebraicGeometry
