module

public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Fréchet--Stein Algebras, Coadmissible Modules, and Admissible Locally Analytic Representations

This module develops the algebraic and functional-analytic foundations of Schneider--Teitelbaum
admissibility for locally analytic representations over non-archimedean normed fields:

1. **Noncommutative extension of scalars and right flatness**:
   `PaperLib.LocallyAnalytic.ExtScalars`, `PaperLib.LocallyAnalytic.IsScalarExtension`, and
   `PaperLib.LocallyAnalytic.RightFlat` define the base-change functor $S \otimes_R -$ for
   arbitrary (possibly noncommutative) ring homomorphisms $\varphi : R \to+* S$, its universal
   property, finite-generation preservation, and right flatness of $\varphi$.
2. **Fréchet--Stein algebras**:
   `PaperLib.LocallyAnalytic.FrechetSteinAlgebra` packages a topological $K$-algebra $A$ as a
   projective limit of left Noetherian Banach $K$-algebras $(A_n)_{n \in \mathbb{N}}$ along
   continuous, right-flat transition homomorphisms $A_{n+1} \to A_n$, together with the constant
   construction `PaperLib.LocallyAnalytic.FrechetSteinAlgebra.ofNoetherian` for any left
   Noetherian Banach $K$-algebra.
3. **Coherent sheaves and coadmissible modules**:
   `PaperLib.LocallyAnalytic.CoherentSheaf` and `PaperLib.LocallyAnalytic.IsCoadmissible`
   define coherent sheaves of finitely generated stage modules $(M_n)_{n \in \mathbb{N}}$ with
   scalar-extension transitions $A_n \otimes_{A_{n+1}} M_{n+1} \xrightarrow{\sim} M_n$ and
   coadmissible $A$-modules $M \simeq_A \varprojlim_n M_n$, proving isomorphism invariance and
   coadmissibility of finitely generated modules over Noetherian Banach algebras.
4. **Admissible locally analytic representations**:
   `PaperLib.LocallyAnalytic.DualActionCompatible` and
   `PaperLib.LocallyAnalytic.IsAdmissibleRep` formalize Schneider--Teitelbaum admissibility of a
   $K$-linear $G$-representation $\rho$ via coadmissibility of its strong topological dual $V'_b$
   over a Fréchet--Stein distribution algebra $D$, with transfer along equivariant continuous
   linear equivalences and finite-dimensional admissibility over Noetherian Banach algebras.

## Main declarations

* `PaperLib.LocallyAnalytic.ExtScalars`, `PaperLib.LocallyAnalytic.IsScalarExtension`,
  `PaperLib.LocallyAnalytic.RightFlat`
* `PaperLib.LocallyAnalytic.FrechetSteinAlgebra`,
  `PaperLib.LocallyAnalytic.FrechetSteinAlgebra.ofNoetherian`
* `PaperLib.LocallyAnalytic.CoherentSheaf`, `PaperLib.LocallyAnalytic.IsCoadmissible`,
  `PaperLib.LocallyAnalytic.IsCoadmissible.of_equiv`,
  `PaperLib.LocallyAnalytic.isCoadmissible_of_finite_ofNoetherian`
* `PaperLib.LocallyAnalytic.DualActionCompatible`, `PaperLib.LocallyAnalytic.IsAdmissibleRep`,
  `PaperLib.LocallyAnalytic.IsAdmissibleRep.of_continuousLinearEquiv`,
  `PaperLib.LocallyAnalytic.isAdmissibleRep_of_finite_ofNoetherian`
-/

public section

namespace PaperLib

namespace LocallyAnalytic

/-! ### Noncommutative extension of scalars and right flatness -/

section ExtScalars

universe uR uS uM

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (φ : R →+* S)

/-- Relation submodule in `S ⊗[ℤ] M` enforcing `(φ r) ⊗ₜ m = 1 ⊗ₜ (r • m)` for extension of
scalars along a possibly noncommutative ring homomorphism `φ : R →+* S`. -/
@[expose] def extScalarsRel (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule S (TensorProduct ℤ S M) :=
  Submodule.span S
    { x : TensorProduct ℤ S M |
      ∃ (r : R) (m : M), x = (φ r) ⊗ₜ[ℤ] m - (1 : S) ⊗ₜ[ℤ] (r • m) }

/-- Extension of scalars `S ⊗_R M` of a left `R`-module `M` along a possibly noncommutative ring
homomorphism `φ : R →+* S`. -/
@[expose] def ExtScalars (M : Type*) [AddCommGroup M] [Module R M] : Type _ :=
  (TensorProduct ℤ S M) ⧸ extScalarsRel φ M

namespace ExtScalars

variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module S P]

instance instAddCommGroup : AddCommGroup (ExtScalars φ M) :=
  inferInstanceAs (AddCommGroup ((TensorProduct ℤ S M) ⧸ extScalarsRel φ M))

instance instModule : Module S (ExtScalars φ M) :=
  inferInstanceAs (Module S ((TensorProduct ℤ S M) ⧸ extScalarsRel φ M))

/-- Pure tensor `s ⊗ m` inside `ExtScalars φ M`. -/
@[expose] def tmul (s : S) (m : M) : ExtScalars φ M :=
  Submodule.Quotient.mk (s ⊗ₜ[ℤ] m)

private theorem induction_on {motive : ExtScalars φ M → Prop} (x : ExtScalars φ M)
    (tmul_case : ∀ s m, motive (tmul φ s m))
    (add_case : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective (extScalarsRel φ M) x
  induction t using TensorProduct.inductionOn with
  | tmul s m => exact tmul_case s m
  | add a b ha hb => exact add_case _ _ ha hb

@[simp]
theorem zero_tmul (m : M) : tmul φ (0 : S) m = 0 := by
  rw [tmul, TensorProduct.zero_tmul]; rfl

@[simp]
theorem tmul_zero (s : S) : tmul φ s (0 : M) = 0 := by
  rw [tmul, TensorProduct.tmul_zero]; rfl

theorem add_tmul (s₁ s₂ : S) (m : M) :
    tmul φ (s₁ + s₂) m = tmul φ s₁ m + tmul φ s₂ m := by
  rw [tmul, TensorProduct.add_tmul]; rfl

theorem tmul_add (s : S) (m₁ m₂ : M) :
    tmul φ s (m₁ + m₂) = tmul φ s m₁ + tmul φ s m₂ := by
  rw [tmul, TensorProduct.tmul_add]; rfl

theorem smul_tmul (s₁ s₂ : S) (m : M) :
    s₁ • tmul φ s₂ m = tmul φ (s₁ * s₂) m := by
  change Submodule.Quotient.mk (s₁ • (s₂ ⊗ₜ[ℤ] m)) = Submodule.Quotient.mk ((s₁ * s₂) ⊗ₜ[ℤ] m)
  rw [TensorProduct.smul_tmul', smul_eq_mul]

theorem tmul_smul (s : S) (r : R) (m : M) :
    tmul φ (s * φ r) m = tmul φ s (r • m) := by
  have hrel : (φ r) ⊗ₜ[ℤ] m - (1 : S) ⊗ₜ[ℤ] (r • m) ∈ extScalarsRel φ M :=
    Submodule.subset_span ⟨r, m, rfl⟩
  have hsmul : s • ((φ r) ⊗ₜ[ℤ] m - (1 : S) ⊗ₜ[ℤ] (r • m)) ∈ extScalarsRel φ M :=
    (extScalarsRel φ M).smul_mem s hrel
  rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, smul_eq_mul, mul_one] at hsmul
  exact (Submodule.Quotient.eq (extScalarsRel φ M)).mpr hsmul

/-- Canonical `φ`-semilinear map `M →ₛₗ[φ] ExtScalars φ M` sending `m ↦ 1 ⊗ m`. -/
@[expose] def canonicalMap : M →ₛₗ[φ] ExtScalars φ M where
  toFun m := tmul φ 1 m
  map_add' m₁ m₂ := tmul_add φ 1 m₁ m₂
  map_smul' r m := by
    change tmul φ 1 (r • m) = φ r • tmul φ 1 m
    rw [smul_tmul, mul_one, ← tmul_smul, one_mul]

theorem canonicalMap_apply (m : M) : canonicalMap φ m = tmul φ 1 m := rfl

private def liftAux (f : M →ₛₗ[φ] P) : TensorProduct ℤ S M →ₗ[S] P :=
  let b : S →ₗ[ℤ] M →ₗ[ℤ] P :=
    { toFun s :=
        { toFun m := s • f m
          map_add' m₁ m₂ := by rw [map_add, smul_add]
          map_smul' z m := by
            change s • f (z • m) = z • (s • f m)
            rw [map_zsmul, smul_comm] }
      map_add' s₁ s₂ := LinearMap.ext fun m ↦ add_smul s₁ s₂ (f m)
      map_smul' z s := LinearMap.ext fun m ↦ by
        change (z • s) • f m = z • (s • f m)
        rw [smul_assoc] }
  let g : TensorProduct ℤ S M →ₗ[ℤ] P := TensorProduct.lift b
  { toFun := g
    map_add' := g.map_add
    map_smul' s x := by
      change g (s • x) = s • g x
      induction x using TensorProduct.inductionOn with
      | tmul s' m =>
        change (TensorProduct.lift b) ((s * s') ⊗ₜ[ℤ] m) = s • (TensorProduct.lift b) (s' ⊗ₜ[ℤ] m)
        rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        exact mul_smul s s' (f m)
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

private theorem liftAux_tmul (f : M →ₛₗ[φ] P) (s : S) (m : M) :
    liftAux φ f (s ⊗ₜ[ℤ] m) = s • f m := by
  change (TensorProduct.lift _) (s ⊗ₜ[ℤ] m) = s • f m
  rw [TensorProduct.lift.tmul]
  rfl

/-- Universal descent of a `φ`-semilinear map `f : M →ₛₗ[φ] P` to an `S`-linear map
`ExtScalars φ M →ₗ[S] P`. -/
def lift (f : M →ₛₗ[φ] P) : ExtScalars φ M →ₗ[S] P :=
  (extScalarsRel φ M).liftQ (liftAux φ f) <| by
    rw [extScalarsRel, Submodule.span_le]
    rintro x ⟨r, m, rfl⟩
    change liftAux φ f ((φ r) ⊗ₜ[ℤ] m - (1 : S) ⊗ₜ[ℤ] (r • m)) = 0
    rw [map_sub, liftAux_tmul, liftAux_tmul, one_smul, map_smulₛₗ, sub_self]

@[simp]
theorem lift_tmul (f : M →ₛₗ[φ] P) (s : S) (m : M) :
    lift φ f (tmul φ s m) = s • f m := by
  change (extScalarsRel φ M).liftQ (liftAux φ f) _ (Submodule.Quotient.mk (s ⊗ₜ[ℤ] m)) =
    s • f m
  rw [Submodule.liftQ_apply, liftAux_tmul]

@[simp]
theorem lift_canonicalMap (f : M →ₛₗ[φ] P) (m : M) :
    lift φ f (canonicalMap φ m) = f m := by
  rw [canonicalMap_apply, lift_tmul, one_smul]

@[ext]
theorem hom_ext {g₁ g₂ : ExtScalars φ M →ₗ[S] P}
    (h : g₁.comp (canonicalMap φ) = g₂.comp (canonicalMap φ)) : g₁ = g₂ := by
  ext x
  induction x using induction_on φ with
  | tmul_case s m =>
    have hm : g₁ (canonicalMap φ m) = g₂ (canonicalMap φ m) := LinearMap.congr_fun h m
    rw [← mul_one s, ← smul_tmul, map_smul, map_smul, ← canonicalMap_apply, hm]
  | add_case x y hx hy => rw [map_add, map_add, hx, hy]

/-- Functorial action of `ExtScalars φ` on `R`-linear maps. -/
def map (f : M →ₗ[R] N) : ExtScalars φ M →ₗ[S] ExtScalars φ N :=
  lift φ ((canonicalMap φ).comp f)

@[simp]
theorem map_tmul (f : M →ₗ[R] N) (s : S) (m : M) :
    map φ f (tmul φ s m) = tmul φ s (f m) := by
  rw [map, lift_tmul, LinearMap.comp_apply, canonicalMap_apply, smul_tmul, mul_one]

@[simp]
theorem map_zero_hom : map φ (0 : M →ₗ[R] N) = 0 := by
  ext m
  simp [canonicalMap_apply]

@[simp]
theorem map_id : map φ (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext m
  simp [canonicalMap_apply]

theorem map_comp {L : Type*} [AddCommGroup L] [Module R L]
    (g : N →ₗ[R] L) (f : M →ₗ[R] N) :
    map φ (g.comp f) = (map φ g).comp (map φ f) := by
  ext m
  simp [canonicalMap_apply]

theorem map_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (map φ f) := by
  intro y
  induction y using induction_on φ with
  | tmul_case s n =>
    obtain ⟨m, rfl⟩ := hf n
    exact ⟨tmul φ s m, map_tmul φ f s m⟩
  | add_case x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]⟩

/-- Extension of scalars preserves finite generation of modules. -/
theorem finite [Module.Finite R M] : Module.Finite S (ExtScalars φ M) := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite R M›.fg_top
  have hspan : ∀ m : M,
      canonicalMap φ m ∈ Submodule.span S (s.image (canonicalMap φ) : Set (ExtScalars φ M)) := by
    intro m
    have hm : m ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m₀ hm₀ =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm₀))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
    | smul r x₀ _ hx₀ =>
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ (φ r) hx₀
  refine ⟨⟨s.image (canonicalMap φ), eq_top_iff.mpr fun x hx ↦ ?_⟩⟩
  clear hx
  induction x using induction_on φ with
  | tmul_case a m =>
    have ha : tmul φ a m = a • canonicalMap φ m := by
      rw [canonicalMap_apply, smul_tmul, mul_one]
    rw [ha]
    exact Submodule.smul_mem _ a (hspan m)
  | add_case x y hx hy => exact Submodule.add_mem _ hx hy

/-- Canonical `S`-linear equivalence identifying `ExtScalars φ (M × N)` with
`ExtScalars φ M × ExtScalars φ N`. -/
def prodEquiv : ExtScalars φ (M × N) ≃ₗ[S] ExtScalars φ M × ExtScalars φ N where
  toFun := (map φ (LinearMap.fst R M N)).prod (map φ (LinearMap.snd R M N))
  invFun p := map φ (LinearMap.inl R M N) p.1 + map φ (LinearMap.inr R M N) p.2
  left_inv x := by
    induction x using induction_on φ with
    | tmul_case s mn =>
      change map φ (LinearMap.inl R M N) (map φ (LinearMap.fst R M N) (tmul φ s mn)) +
        map φ (LinearMap.inr R M N) (map φ (LinearMap.snd R M N) (tmul φ s mn)) = tmul φ s mn
      rw [map_tmul, map_tmul, map_tmul, map_tmul, ← tmul_add]
      congr 1
      ext <;> simp
    | add_case a b ha hb =>
      rw [map_add]
      dsimp only [LinearMap.prod_apply, Prod.fst_add, Prod.snd_add] at ha hb ⊢
      rw [map_add, map_add, add_add_add_comm]
      exact congrArg₂ (· + ·) ha hb
  right_inv p := by
    rcases p with ⟨x, y⟩
    have hx : map φ (LinearMap.fst R M N) (map φ (LinearMap.inl R M N) x) = x := by
      rw [← LinearMap.comp_apply, ← map_comp]
      change map φ LinearMap.id x = x
      rw [map_id, LinearMap.id_apply]
    have hy1 : map φ (LinearMap.fst R M N) (map φ (LinearMap.inr R M N) y) = 0 := by
      rw [← LinearMap.comp_apply, ← map_comp]
      have h0 : (LinearMap.fst R M N).comp (LinearMap.inr R M N) = 0 := by ext; simp
      rw [h0, map_zero_hom, LinearMap.zero_apply]
    have hx2 : map φ (LinearMap.snd R M N) (map φ (LinearMap.inl R M N) x) = 0 := by
      rw [← LinearMap.comp_apply, ← map_comp]
      have h0 : (LinearMap.snd R M N).comp (LinearMap.inl R M N) = 0 := by ext; simp
      rw [h0, map_zero_hom, LinearMap.zero_apply]
    have hy : map φ (LinearMap.snd R M N) (map φ (LinearMap.inr R M N) y) = y := by
      rw [← LinearMap.comp_apply, ← map_comp]
      change map φ LinearMap.id y = y
      rw [map_id, LinearMap.id_apply]
    ext <;> simp [hx, hy1, hx2, hy]
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

end ExtScalars

/-- A `φ`-semilinear map `ψ : M →ₛₗ[φ] M'` exhibits `M'` as the extension of scalars
`S ⊗_R M` if the induced `S`-linear map `ExtScalars.lift φ ψ : ExtScalars φ M →ₗ[S] M'` is
bijective. -/
@[expose] def IsScalarExtension {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module S M'] (ψ : M →ₛₗ[φ] M') : Prop :=
  Function.Bijective (ExtScalars.lift φ ψ)

namespace IsScalarExtension

variable {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']

/-- Any scalar extension `ψ : M →ₛₗ[φ] M'` yields a canonical `S`-linear equivalence
`M' ≃ₗ[S] ExtScalars φ M`. -/
noncomputable def equivExtScalars {ψ : M →ₛₗ[φ] M'} (hψ : IsScalarExtension φ ψ) :
    M' ≃ₗ[S] ExtScalars φ M :=
  (LinearEquiv.ofBijective (ExtScalars.lift φ ψ) hψ).symm

/-- Universal property of `IsScalarExtension` across arbitrary target `S`-modules. -/
theorem existsUnique {ψ : M →ₛₗ[φ] M'} (hψ : IsScalarExtension φ ψ)
    {P : Type*} [AddCommGroup P] [Module S P] (f : M →ₛₗ[φ] P) :
    ∃! g : M' →ₗ[S] P, g.comp ψ = f := by
  let e := hψ.equivExtScalars
  refine ⟨(ExtScalars.lift φ f).comp e.toLinearMap, ?_, ?_⟩
  · ext m
    have hm : e (ψ m) = ExtScalars.canonicalMap φ m := by
      dsimp only [e, equivExtScalars]
      apply (LinearEquiv.ofBijective (ExtScalars.lift φ ψ) hψ).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (ExtScalars.lift_canonicalMap φ ψ m).symm
    simp [hm]
  · intro g hg
    ext x
    have hx : x = ExtScalars.lift φ ψ (e x) := by
      change x = (LinearEquiv.ofBijective (ExtScalars.lift φ ψ) hψ) (e x)
      exact (LinearEquiv.apply_symm_apply _ x).symm
    have hcomp : g.comp (ExtScalars.lift φ ψ) = ExtScalars.lift φ f := by
      ext m
      simpa using LinearMap.congr_fun hg m
    calc
      g x = g (ExtScalars.lift φ ψ (e x)) := congrArg g hx
      _ = (g.comp (ExtScalars.lift φ ψ)) (e x) := rfl
      _ = ExtScalars.lift φ f (e x) := LinearMap.congr_fun hcomp (e x)

/-- Extension of scalars preserves finite generation. -/
theorem finite {ψ : M →ₛₗ[φ] M'} (hψ : IsScalarExtension φ ψ) [Module.Finite R M] :
    Module.Finite S M' :=
  let _ : Module.Finite S (ExtScalars φ M) := ExtScalars.finite φ
  Module.Finite.equiv hψ.equivExtScalars.symm

/-- `ExtScalars.canonicalMap φ` is a scalar extension. -/
theorem canonicalMap :
    IsScalarExtension φ (ExtScalars.canonicalMap φ (M := M)) := by
  have hid : ExtScalars.lift φ (ExtScalars.canonicalMap φ (M := M)) = LinearMap.id := by
    ext m
    simp
  rw [IsScalarExtension, hid]
  exact Function.bijective_id

end IsScalarExtension

/-- Right flatness of a possibly noncommutative ring homomorphism `φ : R →+* S`: the extension of
scalars functor `ExtScalars φ` preserves injectivity of left `R`-linear maps. -/
@[expose] def RightFlat (φ : R →+* S) : Prop :=
  ∀ {M N : Type uM} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N), Function.Injective f → Function.Injective (ExtScalars.map φ f)

private def extScalarsIdEquiv (M : Type uM) [AddCommGroup M] [Module R M] :
    ExtScalars (RingHom.id R) M ≃ₗ[R] M where
  toFun := ExtScalars.lift (RingHom.id R) (LinearMap.id : M →ₗ[R] M)
  invFun := ExtScalars.canonicalMap (RingHom.id R)
  left_inv z := by
    induction z using ExtScalars.induction_on (RingHom.id R) with
    | tmul_case r m =>
      rw [ExtScalars.lift_tmul, LinearMap.id_apply, ExtScalars.canonicalMap_apply,
        ← ExtScalars.tmul_smul, one_mul]
      rfl
    | add_case a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv m := by simp
  map_add' x y := (ExtScalars.lift (RingHom.id R) (LinearMap.id : M →ₗ[R] M)).map_add x y
  map_smul' r x := (ExtScalars.lift (RingHom.id R) (LinearMap.id : M →ₗ[R] M)).map_smul r x

private theorem extScalarsIdEquiv_natural {M N : Type uM} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x : ExtScalars (RingHom.id R) M) :
    f (extScalarsIdEquiv M x) =
      extScalarsIdEquiv N (ExtScalars.map (RingHom.id R) f x) := by
  induction x using ExtScalars.induction_on (RingHom.id R) with
  | tmul_case r m =>
    rw [ExtScalars.map_tmul]
    change f (ExtScalars.lift (RingHom.id R) (LinearMap.id : M →ₗ[R] M)
        (ExtScalars.tmul (RingHom.id R) r m)) =
      ExtScalars.lift (RingHom.id R) (LinearMap.id : N →ₗ[R] N)
        (ExtScalars.tmul (RingHom.id R) r (f m))
    simp [map_smul]
  | add_case a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem rightFlat_id : RightFlat.{uR, uR, uM} (RingHom.id R) := by
  intro M N _ _ _ _ f hf x y hxy
  apply (extScalarsIdEquiv M).injective
  apply hf
  rw [extScalarsIdEquiv_natural, extScalarsIdEquiv_natural, hxy]

end ExtScalars

/-! ### Fréchet--Stein algebras -/

section FrechetStein

universe u v w

/-- A **Fréchet--Stein algebra** structure on a topological `K`-algebra `A` (Schneider--Teitelbaum):
a countable projective system of left Noetherian Banach `K`-algebras `stage n` with continuous,
right-flat transition homomorphisms `transition n : stage (n + 1) →ₐ[K] stage n` and continuous
dense-image projections `proj n : A →ₐ[K] stage n` identifying `A` topologically and algebraically
with `varprojlim_n stage n`. -/
structure FrechetSteinAlgebra (K : Type u) (A : Type v) [NormedField K] [Ring A]
    [TopologicalSpace A] [IsTopologicalRing A] [Algebra K A] [ContinuousSMul K A] where
  /-- The Banach `K`-algebra stage at level `n : ℕ`. -/
  stage : ℕ → Type w
  [normedRingStage : ∀ n, NormedRing (stage n)]
  [normedAlgebraStage : ∀ n, NormedAlgebra K (stage n)]
  [completeStage : ∀ n, CompleteSpace (stage n)]
  [noetherianStage : ∀ n, IsNoetherianRing (stage n)]
  /-- Transition `K`-algebra homomorphisms `A_{n+1} → A_n`. -/
  transition : ∀ n : ℕ, stage (n + 1) →ₐ[K] stage n
  /-- Continuity of each transition map. -/
  continuous_transition : ∀ n : ℕ, Continuous (transition n)
  /-- Right flatness of `A_n` over `A_{n+1}` along `transition n`. -/
  rightFlat_transition : ∀ n : ℕ, RightFlat.{w, w, w} (transition n).toRingHom
  /-- Canonical projection `A → A_n` at each stage `n`. -/
  proj : ∀ n : ℕ, A →ₐ[K] stage n
  /-- Continuity of each stage projection `A → A_n`. -/
  continuous_proj : ∀ n : ℕ, Continuous (proj n)
  /-- Compatibility `transition n ∘ proj (n + 1) = proj n`. -/
  transition_comp_proj : ∀ n : ℕ, (transition n).comp (proj (n + 1)) = proj n
  /-- Density of the image of `A` in every Banach stage `A_n`. -/
  denseRange_proj : ∀ n : ℕ, DenseRange (proj n)
  /-- Identification of `A` with the projective limit of `(stage n, transition n)`. -/
  bijective_projLimit :
    Function.Bijective (fun a : A ↦
      (⟨fun n ↦ proj n a, fun n ↦ AlgHom.congr_fun (transition_comp_proj n) a⟩ :
        { x : ∀ n, stage n // ∀ n, transition n (x (n + 1)) = x n }))
  /-- The topology on `A` is induced by the stage projections `(proj n)_{n ∈ ℕ}`. -/
  isInducing_projLimit : Topology.IsInducing (fun a : A ↦ fun n ↦ proj n a)

attribute [instance] FrechetSteinAlgebra.normedRingStage FrechetSteinAlgebra.normedAlgebraStage
  FrechetSteinAlgebra.completeStage FrechetSteinAlgebra.noetherianStage

namespace FrechetSteinAlgebra

/-- Any left Noetherian Banach `K`-algebra is canonically a constant Fréchet--Stein algebra. -/
@[expose] def ofNoetherian (K : Type u) (A : Type v) [NormedField K] [NormedRing A]
    [NormedAlgebra K A] [CompleteSpace A] [IsNoetherianRing A] :
    FrechetSteinAlgebra.{u, v, v} K A where
  stage _ := A
  transition _ := AlgHom.id K A
  continuous_transition _ := continuous_id
  rightFlat_transition _ := rightFlat_id
  proj _ := AlgHom.id K A
  continuous_proj _ := continuous_id
  transition_comp_proj _ := rfl
  denseRange_proj _ := denseRange_id
  bijective_projLimit :=
    ⟨fun _ _ h ↦ congrFun (congrArg Subtype.val h) 0,
      fun x ↦ ⟨x.1 0, Subtype.ext <| funext fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => exact ih.trans (x.2 n).symm⟩⟩
  isInducing_projLimit := by
    rw [Topology.isInducing_iff]
    refine le_antisymm ?_ ?_
    · exact continuous_iff_le_induced.mp (continuous_pi fun _ ↦ continuous_id)
    · intro U hU
      exact isOpen_induced_iff.mpr
        ⟨Set.pi {0} fun _ ↦ U, isOpen_set_pi (Set.finite_singleton 0) fun _ _ ↦ hU,
          by ext a; simp⟩

end FrechetSteinAlgebra

end FrechetStein

/-! ### Coherent sheaves and coadmissible modules -/

section Coadmissible

universe u v w

variable {K : Type u} {A : Type v} [NormedField K] [Ring A] [TopologicalSpace A]
  [IsTopologicalRing A] [Algebra K A] [ContinuousSMul K A]

/-- A **coherent sheaf** of modules over a Fréchet--Stein algebra `F` (Schneider--Teitelbaum): a
projective system of finitely generated left `F.stage n`-modules `(stageMod n)_{n ∈ ℕ}` whose
transition maps `transMap n : stageMod (n + 1) → stageMod n` induce isomorphisms
`F.stage n ⊗_{F.stage (n + 1)} stageMod (n + 1) ≃ stageMod n`. -/
structure CoherentSheaf (F : FrechetSteinAlgebra.{u, v, w} K A) where
  /-- Left `F.stage n`-module at stage `n`. -/
  stageMod : ℕ → Type w
  [addCommGroupStageMod : ∀ n, AddCommGroup (stageMod n)]
  [moduleStageMod : ∀ n, Module (F.stage n) (stageMod n)]
  [finiteStageMod : ∀ n, Module.Finite (F.stage n) (stageMod n)]
  /-- Semilinear transition maps `M_{n+1} → M_n` along `F.transition n`. -/
  transMap : ∀ n : ℕ, stageMod (n + 1) →ₛₗ[(F.transition n).toRingHom] stageMod n
  /-- Each transition exhibits `M_n` as extension of scalars of `M_{n+1}`. -/
  isScalarExtension_transMap :
    ∀ n : ℕ, IsScalarExtension (F.transition n).toRingHom (transMap n)

attribute [instance] CoherentSheaf.addCommGroupStageMod
  CoherentSheaf.moduleStageMod CoherentSheaf.finiteStageMod

namespace CoherentSheaf

/-- Global sections (projective limit `varprojlim_n M_n`) of a coherent sheaf `S`. -/
@[expose] def GlobalSections {F : FrechetSteinAlgebra.{u, v, w} K A} (S : CoherentSheaf F) :
    Type w :=
  { x : ∀ n, S.stageMod n // ∀ n, S.transMap n (x (n + 1)) = x n }

namespace GlobalSections

variable {F : FrechetSteinAlgebra.{u, v, w} K A} (S : CoherentSheaf F)

instance instZero : Zero (GlobalSections S) := ⟨⟨0, fun _ ↦ map_zero _⟩⟩

instance instAdd : Add (GlobalSections S) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, fun n ↦ by simp only [Pi.add_apply, map_add, x.2 n, y.2 n]⟩⟩

instance instNeg : Neg (GlobalSections S) :=
  ⟨fun x ↦ ⟨-x.1, fun n ↦ by simp only [Pi.neg_apply, map_neg, x.2 n]⟩⟩

instance instSub : Sub (GlobalSections S) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, fun n ↦ by simp only [Pi.sub_apply, map_sub, x.2 n, y.2 n]⟩⟩

instance instNSMul : SMul ℕ (GlobalSections S) :=
  ⟨fun k x ↦ ⟨k • x.1, fun n ↦ by simp only [Pi.smul_apply, map_nsmul, x.2 n]⟩⟩

instance instZSMul : SMul ℤ (GlobalSections S) :=
  ⟨fun k x ↦ ⟨k • x.1, fun n ↦ by simp only [Pi.smul_apply, map_zsmul, x.2 n]⟩⟩

instance instAddCommGroup : AddCommGroup (GlobalSections S) :=
  Function.Injective.addCommGroup (Subtype.val : GlobalSections S → ∀ n, S.stageMod n)
    Subtype.val_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module A (GlobalSections S) where
  smul a x := ⟨fun n ↦ F.proj n a • x.1 n, fun n ↦ by
    rw [map_smulₛₗ, x.2 n]
    congr 1
    exact AlgHom.congr_fun (F.transition_comp_proj n) a⟩
  one_smul x := Subtype.ext <| funext fun n ↦ by
    change F.proj n 1 • x.1 n = x.1 n
    rw [map_one, one_smul]
  mul_smul a b x := Subtype.ext <| funext fun n ↦ by
    change F.proj n (a * b) • x.1 n = F.proj n a • (F.proj n b • x.1 n)
    rw [map_mul, mul_smul]
  smul_zero a := Subtype.ext <| funext fun n ↦ by
    change F.proj n a • (0 : S.stageMod n) = 0
    rw [smul_zero]
  smul_add a x y := Subtype.ext <| funext fun n ↦ by
    change F.proj n a • (x.1 n + y.1 n) = F.proj n a • x.1 n + F.proj n a • y.1 n
    rw [smul_add]
  add_smul a b x := Subtype.ext <| funext fun n ↦ by
    change F.proj n (a + b) • x.1 n = F.proj n a • x.1 n + F.proj n b • x.1 n
    rw [map_add, add_smul]
  zero_smul x := Subtype.ext <| funext fun n ↦ by
    change F.proj n 0 • x.1 n = 0
    rw [map_zero, zero_smul]

end GlobalSections

end CoherentSheaf

/-- A left `A`-module `M` is **coadmissible** over a Fréchet--Stein algebra `F` if `M` is
`A`-linearly isomorphic to the global sections `S.GlobalSections` of some coherent sheaf `S` for
`F`. -/
def IsCoadmissible (F : FrechetSteinAlgebra.{u, v, w} K A) (M : Type*) [AddCommGroup M]
    [Module A M] : Prop :=
  ∃ S : CoherentSheaf F, Nonempty (M ≃ₗ[A] S.GlobalSections)

/-- Unfolding characterization of coadmissibility over `F`. -/
theorem isCoadmissible_iff (F : FrechetSteinAlgebra.{u, v, w} K A) (M : Type*) [AddCommGroup M]
    [Module A M] :
    IsCoadmissible F M ↔ ∃ S : CoherentSheaf F, Nonempty (M ≃ₗ[A] S.GlobalSections) :=
  Iff.rfl

/-- Coadmissibility transfers along `A`-linear equivalences. -/
theorem IsCoadmissible.of_equiv {F : FrechetSteinAlgebra.{u, v, w} K A} {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (hM : IsCoadmissible F M) (e : M ≃ₗ[A] N) : IsCoadmissible F N := by
  obtain ⟨S, ⟨eS⟩⟩ := hM
  exact ⟨S, ⟨e.symm.trans eS⟩⟩

/-- Coadmissibility is invariant under `A`-linear equivalences. -/
theorem isCoadmissible_congr {F : FrechetSteinAlgebra.{u, v, w} K A} {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    IsCoadmissible F M ↔ IsCoadmissible F N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end Coadmissible

section CoadmissibleNoetherian

universe u v

private theorem isCoadmissible_of_finite_ofNoetherian_same (K : Type u) (A : Type v) (M : Type v)
    [NormedField K] [NormedRing A] [NormedAlgebra K A] [CompleteSpace A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsCoadmissible (FrechetSteinAlgebra.ofNoetherian K A) M := by
  let S : CoherentSheaf (FrechetSteinAlgebra.ofNoetherian K A) :=
    { stageMod := fun _ ↦ M
      addCommGroupStageMod := fun _ ↦ inferInstance
      moduleStageMod := fun _ ↦ inferInstanceAs (Module A M)
      finiteStageMod := fun _ ↦ inferInstanceAs (Module.Finite A M)
      transMap := fun _ ↦ (LinearMap.id : M →ₗ[A] M)
      isScalarExtension_transMap := fun _ ↦ by
        change Function.Bijective (ExtScalars.lift (RingHom.id A) (LinearMap.id : M →ₗ[A] M))
        refine ⟨fun x y hxy ↦ ?_, fun m ↦ ⟨ExtScalars.canonicalMap (RingHom.id A) m, by simp⟩⟩
        have hinv : ∀ z : ExtScalars (RingHom.id A) M,
            ExtScalars.canonicalMap (RingHom.id A)
              (ExtScalars.lift (RingHom.id A) (LinearMap.id : M →ₗ[A] M) z) = z := by
          intro z
          induction z using ExtScalars.induction_on (RingHom.id A) with
          | tmul_case a m =>
            rw [ExtScalars.lift_tmul, LinearMap.id_apply, ExtScalars.canonicalMap_apply,
              ← ExtScalars.tmul_smul, one_mul]
            rfl
          | add_case u v hu hv => rw [map_add, map_add, hu, hv]
        calc
          x = ExtScalars.canonicalMap (RingHom.id A)
              (ExtScalars.lift (RingHom.id A) (LinearMap.id : M →ₗ[A] M) x) := (hinv x).symm
          _ = ExtScalars.canonicalMap (RingHom.id A)
              (ExtScalars.lift (RingHom.id A) (LinearMap.id : M →ₗ[A] M) y) := congrArg _ hxy
          _ = y := hinv y }
  refine ⟨S, ⟨?_⟩⟩
  exact
    { toFun m := ⟨fun _ ↦ m, fun _ ↦ rfl⟩
      invFun x := x.1 0
      left_inv _ := rfl
      right_inv x := Subtype.ext <| funext fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => exact ih.trans (x.2 n).symm
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Every finitely generated left module over a left Noetherian Banach `K`-algebra `A` is
coadmissible for the constant Fréchet--Stein structure `FrechetSteinAlgebra.ofNoetherian K A`. -/
theorem isCoadmissible_of_finite_ofNoetherian (K : Type u) (A : Type v) (M : Type*)
    [NormedField K] [NormedRing A] [NormedAlgebra K A] [CompleteSpace A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsCoadmissible (FrechetSteinAlgebra.ofNoetherian K A) M := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A M
  let Q : Type v := (Fin k → A) ⧸ LinearMap.ker f
  have hQ : IsCoadmissible (FrechetSteinAlgebra.ofNoetherian K A) Q :=
    isCoadmissible_of_finite_ofNoetherian_same K A Q
  exact hQ.of_equiv (f.quotKerEquivOfSurjective hf)

end CoadmissibleNoetherian

/-! ### Admissible locally analytic representations -/

section AdmissibleRep

universe u v w

variable {K : Type u} {G : Type*} {D : Type v} [NormedField K] [Group G]
  [Ring D] [TopologicalSpace D] [IsTopologicalRing D] [Algebra K D] [ContinuousSMul K D]

/-- Compatibility of a `D`-module structure on the strong topological dual `StrongDual K V` with a
`K`-linear `G`-representation `ρ` along the Dirac homomorphism `dirac : G →* D`:
`(dirac g • ℓ) v = ℓ (ρ g⁻¹ v)` for all `g ∈ G`, `ℓ ∈ V'_b`, and `v ∈ V`. -/
def DualActionCompatible {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (ρ : Representation K G V) (dirac : G →* D) [Module D (StrongDual K V)] : Prop :=
  ∀ (g : G) (ℓ : StrongDual K V) (v : V), (dirac g • ℓ) v = ℓ (ρ g⁻¹ v)

/-- A `K`-linear `G`-representation `ρ` on a topological `K`-vector space `V` is **admissible**
over a Fréchet--Stein distribution algebra `(F, dirac)` (in the sense of Schneider--Teitelbaum) if
the `D`-action on the strong topological dual `StrongDual K V` is compatible with the
contragredient `G`-action and `StrongDual K V` is a coadmissible `D`-module. -/
def IsAdmissibleRep (F : FrechetSteinAlgebra.{u, v, w} K D) (dirac : G →* D)
    {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (ρ : Representation K G V) [Module D (StrongDual K V)] : Prop :=
  DualActionCompatible ρ dirac ∧ IsCoadmissible F (StrongDual K V)

/-- Unfolding characterization of `IsAdmissibleRep`. -/
theorem isAdmissibleRep_iff (F : FrechetSteinAlgebra.{u, v, w} K D) (dirac : G →* D)
    {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (ρ : Representation K G V) [Module D (StrongDual K V)] :
    IsAdmissibleRep F dirac ρ ↔
      DualActionCompatible ρ dirac ∧ IsCoadmissible F (StrongDual K V) :=
  Iff.rfl

/-- Every admissible representation has a coadmissible strong dual `StrongDual K V`. -/
theorem IsAdmissibleRep.isCoadmissible_strongDual {F : FrechetSteinAlgebra.{u, v, w} K D}
    {dirac : G →* D} {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    {ρ : Representation K G V} [Module D (StrongDual K V)]
    (h : IsAdmissibleRep F dirac ρ) : IsCoadmissible F (StrongDual K V) :=
  h.2

/-- Every admissible representation satisfies contragredient compatibility with `dirac`. -/
theorem IsAdmissibleRep.dualActionCompatible {F : FrechetSteinAlgebra.{u, v, w} K D}
    {dirac : G →* D} {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    {ρ : Representation K G V} [Module D (StrongDual K V)]
    (h : IsAdmissibleRep F dirac ρ) : DualActionCompatible ρ dirac :=
  h.1

/-- Admissibility of locally analytic representations transfers along `G`-equivariant continuous
`K`-linear equivalences whose transposed dual equivalence is `D`-linear. -/
theorem IsAdmissibleRep.of_continuousLinearEquiv {F : FrechetSteinAlgebra.{u, v, w} K D}
    {dirac : G →* D} {V W : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W]
    {ρ : Representation K G V} {σ : Representation K G W}
    [Module D (StrongDual K V)] [Module D (StrongDual K W)]
    (hρ : IsAdmissibleRep F dirac ρ) (e : V ≃L[K] W)
    (heG : ∀ (g : G) (v : V), e (ρ g v) = σ g (e v))
    (heD : ∀ (d : D) (ℓ : StrongDual K W),
      (d • ℓ).comp e.toContinuousLinearMap = d • (ℓ.comp e.toContinuousLinearMap)) :
    IsAdmissibleRep F dirac σ := by
  refine ⟨fun g ℓ w ↦ ?_, ?_⟩
  · have hg : e (ρ g⁻¹ (e.symm w)) = σ g⁻¹ w := by
      rw [heG, ContinuousLinearEquiv.apply_symm_apply]
    have h1 : (dirac g • (ℓ.comp e.toContinuousLinearMap)) (e.symm w) =
        (ℓ.comp e.toContinuousLinearMap) (ρ g⁻¹ (e.symm w)) :=
      hρ.1 g (ℓ.comp e.toContinuousLinearMap) (e.symm w)
    have h2 : (dirac g • (ℓ.comp e.toContinuousLinearMap)) (e.symm w) =
        ((dirac g • ℓ).comp e.toContinuousLinearMap) (e.symm w) := by
      rw [heD]
    rw [h2] at h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hg] at h1
    exact h1
  · let eDual : StrongDual K W ≃ₗ[D] StrongDual K V :=
      { toFun ℓ := ℓ.comp e.toContinuousLinearMap
        invFun η := η.comp e.symm.toContinuousLinearMap
        left_inv ℓ := by ext w; simp
        right_inv η := by ext v; simp
        map_add' ℓ₁ ℓ₂ := by ext v; simp
        map_smul' d ℓ := heD d ℓ }
    exact hρ.2.of_equiv eDual.symm

end AdmissibleRep

section AdmissibleRepNoetherian

universe u v

/-- Any `K`-linear `G`-representation `ρ` on a topological `K`-vector space `V` whose strong dual
is finitely generated over a left Noetherian Banach `K`-algebra `D` and compatible with `dirac` is
admissible over `FrechetSteinAlgebra.ofNoetherian K D`. -/
theorem isAdmissibleRep_of_finite_ofNoetherian (K : Type u) {G : Type*} (D : Type v)
    (V : Type*) [NormedField K] [Group G] [NormedRing D] [NormedAlgebra K D]
    [CompleteSpace D] [IsNoetherianRing D] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    {dirac : G →* D} {ρ : Representation K G V} [Module D (StrongDual K V)]
    (hcompat : DualActionCompatible ρ dirac) [Module.Finite D (StrongDual K V)] :
    IsAdmissibleRep (FrechetSteinAlgebra.ofNoetherian K D) dirac ρ :=
  ⟨hcompat, isCoadmissible_of_finite_ofNoetherian K D (StrongDual K V)⟩

end AdmissibleRepNoetherian

end LocallyAnalytic

end PaperLib
