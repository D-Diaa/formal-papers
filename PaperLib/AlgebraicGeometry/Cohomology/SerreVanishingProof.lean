module

public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre

import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Proof of Serre's Vanishing Theorem

This module contains the complete proof under standard Lean axioms of Serre's vanishing theorem
(`AlgebraicGeometry.SerreVanishingProof.serre_vanishing_proof`), establishing that for a proper
scheme `X` over a Noetherian commutative ring `R`, an ample invertible sheaf `L` on `X`, and a
coherent `𝒪_X`-module `M`, there exists `m₀ : ℤ` such that `H^q(X, M ⊗ L^{⊗ m}) = 0` for all
`m ≥ m₀` and all `q > 0`.

The proof proceeds in four steps:
1. **Section extension and local surjectivity for quasi-coherent modules**: extending sections of a
   quasi-coherent `𝒪_X`-module `M` from `X_s` to global sections of `L^{⊗ k} ⊗ M`, and showing that
   tensoring with `s^{⊗ k}` is surjective on sections over opens contained in `X_s`.
2. **Serre's Theorem A on projective space**: every coherent module `N` on
   `ℙ^n_R = Proj (Sym_R (Fin (n + 1) → R))` is a quotient of a finite direct sum
   `𝒪_ℙ(-k)^I` for some `k : ℕ` and finite type `I`.
3. **Serre vanishing on projective space**: descending induction on cohomological degree `q` from
   `q ≥ n + 1` down to `q = 1` using Serre's Theorem A, the cohomology long exact sequence, and
   higher-cohomology vanishing for twisting sheaves `𝒪_ℙ(m)` with `m > -(n + 1)`.
4. **Reduction from `(X, L, M)` to `ℙ^n_R`**: using the Serre–Grothendieck embedding theorem to
   realize `L^{⊗ d}` (`d ≥ 1`) as the pullback of `𝒪_ℙ(1)` along a closed immersion `f : X ↪ ℙ^n_R`,
   pushing forward `M ⊗ L^{⊗ j}` for `j : Fin d`, and comparing cohomology via the closed-immersion
   pushforward isomorphism and the projection formula.

## Main declarations

* `AlgebraicGeometry.SerreVanishingProof.serre_vanishing_proof`:
  Serre's vanishing theorem under standard Lean axioms for a coherent `𝒪_X`-module `M` and an
  ample invertible
  sheaf `L` on a proper scheme `X` over a Noetherian commutative ring `R`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SerreVanishingProof

/-! ### 1. Section Extension and Local Surjectivity for Quasi-Coherent Modules -/

section TensorPowerSections

variable {X : Scheme.{u}}

private lemma isQuasicoherent_invertibleObj (L : InvertibleSheaf X) : L.obj.IsQuasicoherent :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  inferInstance

private lemma isLocallyFree_invertibleObj (L : InvertibleSheaf X) : L.obj.IsLocallyFree :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsLocallyFree

private lemma isFiniteType_invertibleObj (L : InvertibleSheaf X) : L.obj.IsFiniteType :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

private lemma isFinitePresentation_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFinitePresentation

private lemma subsingleton_cohomology_congr {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- Bilinear pairing `Γ(A, U) →ₗ Γ(B, U) →ₗ Γ(A ⊗ B, U)` induced by the lax monoidal sections
functor. -/
private def tmulMap (A B : X.Modules) (U : X.Opens) :
    Γ(A, U) →ₗ[Γ(X, U)] Γ(B, U) →ₗ[Γ(X, U)] Γ(A ⊗ B, U) :=
  TensorProduct.curry (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A B).hom

/-- Pure tensor of sections `s ∈ Γ(A, U)` and `t ∈ Γ(B, U)` in `Γ(A ⊗ B, U)`. -/
private def tmulMod (A B : X.Modules) (U : X.Opens) (s : Γ(A, U)) (t : Γ(B, U)) :
    Γ(A ⊗ B, U) :=
  tmulMap A B U s t

private lemma tmulMod_smul_left (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(A, U)) (t : Γ(B, U)) :
    tmulMod A B U (r • s) t = r • tmulMod A B U s t := by
  dsimp only [tmulMod]
  rw [map_smul, LinearMap.smul_apply]

private lemma tmulMod_smul_right (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(A, U)) (t : Γ(B, U)) :
    tmulMod A B U s (r • t) = r • tmulMod A B U s t :=
  map_smul (tmulMap A B U s) r t

private lemma tmulMod_add_right (A B : X.Modules) (U : X.Opens) (s : Γ(A, U))
    (t₁ t₂ : Γ(B, U)) :
    tmulMod A B U s (t₁ + t₂) = tmulMod A B U s t₁ + tmulMod A B U s t₂ :=
  map_add (tmulMap A B U s) t₁ t₂

private lemma tmulMod_sub_right (A B : X.Modules) (U : X.Opens) (s : Γ(A, U))
    (t₁ t₂ : Γ(B, U)) :
    tmulMod A B U s (t₁ - t₂) = tmulMod A B U s t₁ - tmulMod A B U s t₂ :=
  map_sub (tmulMap A B U s) t₁ t₂

private lemma tmulMod_zero_right (A B : X.Modules) (U : X.Opens) (s : Γ(A, U)) :
    tmulMod A B U s 0 = 0 :=
  map_zero (tmulMap A B U s)

private lemma map_tmulMod (A B : X.Modules) {U V : X.Opens} (j : V ⟶ U)
    (s : Γ(A, U)) (t : Γ(B, U)) :
    (A ⊗ B).presheaf.map j.op (tmulMod A B U s t) =
      tmulMod A B V (A.presheaf.map j.op s) (B.presheaf.map j.op t) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf := _root_.SheafOfModules.forget _
  let : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  have hnat := PresheafOfModules.naturality_apply (Functor.LaxMonoidal.μ F A B) j.op
    (s ⊗ₜ[Γ(X, U)] t)
  exact hnat.symm

/-- Iterated left tensor power `L^{⊗ k} ⊗ M` for an invertible sheaf `L` and arbitrary `M`. -/
private def tensorPowLeftMod (L : InvertibleSheaf X) (M : X.Modules) : ℕ → X.Modules
  | 0 => M
  | k + 1 => L.obj ⊗ tensorPowLeftMod L M k

private lemma isQuasicoherent_tensorPowLeftMod (L : InvertibleSheaf X) (M : X.Modules)
    [M.IsQuasicoherent] : ∀ k : ℕ, (tensorPowLeftMod L M k).IsQuasicoherent
  | 0 => ‹M.IsQuasicoherent›
  | k + 1 => by
    have : L.obj.IsQuasicoherent := isQuasicoherent_invertibleObj L
    have : (tensorPowLeftMod L M k).IsQuasicoherent := isQuasicoherent_tensorPowLeftMod L M k
    change (L.obj ⊗ tensorPowLeftMod L M k).IsQuasicoherent
    infer_instance

/-- Pure-tensor section `s^{⊗ k} ⊗ t ∈ Γ(tensorPowLeftMod L M k, U)`. -/
private def tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules) :
    (k : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(M, U) → Γ(tensorPowLeftMod L M k, U)
  | 0, _, _, t => t
  | k + 1, U, s, t =>
    tmulMod L.obj (tensorPowLeftMod L M k) U s (tensorPowLeftModSection L M k U s t)

private lemma map_tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    (tensorPowLeftMod L M k).presheaf.map j.op (tensorPowLeftModSection L M k U s t) =
      tensorPowLeftModSection L M k V (L.obj.presheaf.map j.op s) (M.presheaf.map j.op t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (L.obj ⊗ tensorPowLeftMod L M k).presheaf.map j.op
      (tmulMod L.obj (tensorPowLeftMod L M k) U s (tensorPowLeftModSection L M k U s t)) = _
    rw [map_tmulMod, ih]
    rfl

private lemma tensorPowLeftModSection_smul_left (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    tensorPowLeftModSection L M k U (r • s) t = r ^ k • tensorPowLeftModSection L M k U s t := by
  induction k with
  | zero => change (t : Γ(M, U)) = r ^ 0 • t; rw [pow_zero, one_smul]
  | succ k ih =>
    change tmulMod L.obj (tensorPowLeftMod L M k) U (r • s)
        (tensorPowLeftModSection L M k U (r • s) t) =
      r ^ (k + 1) • tmulMod L.obj (tensorPowLeftMod L M k) U s
        (tensorPowLeftModSection L M k U s t)
    rw [ih, tmulMod_smul_left, tmulMod_smul_right, smul_smul, ← pow_succ']

private lemma tensorPowLeftModSection_smul_right (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    tensorPowLeftModSection L M k U s (r • t) = r • tensorPowLeftModSection L M k U s t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tmulMod L.obj (tensorPowLeftMod L M k) U s
        (tensorPowLeftModSection L M k U s (r • t)) =
      r • tmulMod L.obj (tensorPowLeftMod L M k) U s (tensorPowLeftModSection L M k U s t)
    rw [ih, tmulMod_smul_right]

/-- Multiply a section of `tensorPowLeftMod L M m` on the left by `d` factors of `s`. -/
private def mulPowModSection (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ} :
    (d : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(tensorPowLeftMod L M m, U) →
      Γ(tensorPowLeftMod L M (m + d), U)
  | 0, _, _, w => w
  | d + 1, U, s, w =>
    tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s w)

private lemma map_mulPowModSection (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ}
    (d : ℕ) {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    (tensorPowLeftMod L M (m + d)).presheaf.map j.op (mulPowModSection L d U s w) =
      mulPowModSection L d V (L.obj.presheaf.map j.op s)
        ((tensorPowLeftMod L M m).presheaf.map j.op w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (L.obj ⊗ tensorPowLeftMod L M (m + d)).presheaf.map j.op
      (tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s w)) = _
    rw [map_tmulMod, ih]
    rfl

private lemma mulPowModSection_sub (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ}
    (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (w₁ w₂ : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U s (w₁ - w₂) =
      mulPowModSection L d U s w₁ - mulPowModSection L d U s w₂ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s (w₁ - w₂)) = _
    rw [ih, tmulMod_sub_right]
    rfl

private lemma mulPowModSection_zero (L : InvertibleSheaf X) (M : X.Modules) (m d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    mulPowModSection L (M := M) (m := m) d U s 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s 0) = 0
    rw [ih, tmulMod_zero_right]

private lemma mulPowModSection_smul_right (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ}
    (d : ℕ) (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U s (r • w) = r • mulPowModSection L d U s w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s (r • w)) = _
    rw [ih, tmulMod_smul_right]
    rfl

private lemma mulPowModSection_smul (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ}
    (d : ℕ) (U : X.Opens) (r : Γ(X, U)) (e : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U (r • e) w = mulPowModSection L d U e (r ^ d • w) := by
  induction d with
  | zero => change (w : Γ(tensorPowLeftMod L M m, U)) = r ^ 0 • w; rw [pow_zero, one_smul]
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U (r • e)
        (mulPowModSection L d U (r • e) w) =
      tmulMod L.obj (tensorPowLeftMod L M (m + d)) U e
        (mulPowModSection L d U e (r ^ (d + 1) • w))
    rw [tmulMod_smul_left, ih, ← tmulMod_smul_right, ← mulPowModSection_smul_right,
      smul_smul, ← pow_succ']

private lemma mulPowModSection_tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules)
    (m d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    mulPowModSection L d U s (tensorPowLeftModSection L M m U s t) =
      tensorPowLeftModSection L M (m + d) U s t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s
        (mulPowModSection L d U s (tensorPowLeftModSection L M m U s t)) =
      tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s
        (tensorPowLeftModSection L M (m + d) U s t)
    rw [ih]

/-- **Section extension from `X_s` for arbitrary quasi-coherent modules**: on a quasi-compact
quasi-separated scheme `X`, any section `t ∈ Γ(M, X_s)` of a quasi-coherent `𝒪_X`-module `M` over
the nonvanishing locus `X_s` of `s ∈ Γ(L, ⊤)` extends after multiplying by `s^{⊗ k}` to a global
section `u ∈ Γ(L^{⊗ k} ⊗ M, ⊤)`. -/
private theorem exists_tensorPowLeftModSection_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (M : X.Modules) [M.IsQuasicoherent]
    (s : Γ(L.obj, ⊤)) (t : Γ(M, L.obj.nonvanishingLocus s)) :
    ∃ (k : ℕ) (u : Γ(tensorPowLeftMod L M k, ⊤)),
      (tensorPowLeftMod L M k).presheaf.map (L.obj.nonvanishingLocus s).leTop.op u =
        tensorPowLeftModSection L M k (L.obj.nonvanishingLocus s)
          (L.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op s) t := by
  classical
  let Us : X.Opens := L.obj.nonvanishingLocus s
  have hchart (x : X) : ∃ W : X.affineOpens, x ∈ W.1 ∧
      ∃ (T : X.Opens) (_ : SheafOfModules.free (R := X.ringCatSheaf.over T) PUnit ≅ L.obj.over T),
        W.1 ≤ T := by
    obtain ⟨T, tr, hxT⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWT⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxT T.isOpen
    exact ⟨⟨W, hW⟩, hxW, T, tr, hWT⟩
  choose W hxW T tr hWT using hchart
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((W x).1 : Set X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hFcov : (⊤ : X.Opens) ≤ ⨆ i : F, (W i.1).1 := fun x _ ↦ by
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hxz⟩
  let e (i : F) : Γ(L.obj, (W i.1).1) := L.obj.presheaf.map (homOfLE (hWT i.1)).op
    (Scheme.Modules.trivializationGenerator L.obj (tr i.1))
  let f (i : F) : Γ(X, (W i.1).1) := Scheme.Modules.trivializationCoordinate L.obj (tr i.1)
    (homOfLE (hWT i.1)) (L.obj.presheaf.map (W i.1).1.leTop.op s)
  have hsf (i : F) : L.obj.presheaf.map (W i.1).1.leTop.op s = f i • e i :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj (tr i.1)
      (homOfLE (hWT i.1)) (L.obj.presheaf.map (W i.1).1.leTop.op s)
  have hbasic (i : F) : X.basicOpen (f i) = (W i.1).1 ⊓ Us := by
    rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen (tr i.1) (homOfLE (hWT i.1)),
      Scheme.Modules.nonvanishingLocus_map]
  have hext (i : F) := M.exists_pow_smul_eq_map (W i.1).2 (f i) (hbasic i) inf_le_left
    (M.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op t)
  choose m₀ v₀ hv₀ using hext
  let m : ℕ := Finset.univ.sup m₀
  have hm_ge (i : F) : m₀ i ≤ m := Finset.le_sup (f := m₀) (Finset.mem_univ i)
  let v (i : F) : Γ(M, (W i.1).1) := f i ^ (m - m₀ i) • v₀ i
  let w (i : F) : Γ(tensorPowLeftMod L M m, (W i.1).1) :=
    tensorPowLeftModSection L M m (W i.1).1 (e i) (v i)
  let target₀ : Γ(tensorPowLeftMod L M m, Us) :=
    tensorPowLeftModSection L M m Us (L.obj.presheaf.map Us.leTop.op s) t
  have hw_res (i : F) : (tensorPowLeftMod L M m).presheaf.map
      (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (w i) =
      (tensorPowLeftMod L M m).presheaf.map
        (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op target₀ := by
    have hv_res : M.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (v i) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (f i) ^ m •
          M.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op t := by
      rw [Scheme.Modules.map_smul, map_pow, ← hv₀ i, smul_smul, ← pow_add,
        Nat.sub_add_cancel (hm_ge i)]
    have hs_res : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
        (L.obj.presheaf.map Us.leTop.op s) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (e i) := by
      have htop : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
          (L.obj.presheaf.map Us.leTop.op s) =
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op
            (L.obj.presheaf.map (W i.1).1.leTop.op s) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    dsimp only [w, target₀]
    rw [map_tensorPowLeftModSection, map_tensorPowLeftModSection, hv_res,
      hs_res, tensorPowLeftModSection_smul_right, tensorPowLeftModSection_smul_left]
  have : (tensorPowLeftMod L M m).IsQuasicoherent := isQuasicoherent_tensorPowLeftMod L M m
  have hoverlap (p : F × F) : ∃ d₀ : ℕ,
      X.presheaf.map (homOfLE (inf_le_left : (W p.1.1).1 ⊓ (W p.2.1).1 ≤ (W p.1.1).1)).op
          (f p.1) ^ d₀ •
        ((tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_left).op (w p.1) -
          (tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_right).op (w p.2)) = 0 := by
    let O : X.Opens := (W p.1.1).1 ⊓ (W p.2.1).1
    have hOc : IsCompact (O : Set X) :=
      QuasiSeparatedSpace.inter_isCompact ((W p.1.1).1 : Set X) ((W p.2.1).1 : Set X)
        (W p.1.1).1.isOpen (W p.1.1).2.isCompact (W p.2.1).1.isOpen (W p.2.1).2.isCompact
    let fp := X.presheaf.map (homOfLE (inf_le_left : O ≤ (W p.1.1).1)).op (f p.1)
    refine (tensorPowLeftMod L M m).exists_pow_smul_eq_zero_of_isCompact hOc fp _ ?_
    have hbo : X.basicOpen fp ≤ O ⊓ Us := by
      rw [X.basicOpen_res, hbasic p.1]; exact inf_le_inf_left O inf_le_right
    have h1 : X.basicOpen fp ≤ (W p.1.1).1 ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_left)
    have h2 : X.basicOpen fp ≤ (W p.2.1).1 ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_right)
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, sub_eq_zero,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_left)
        (homOfLE h1 ≫ homOfLE inf_le_left),
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_right)
        (homOfLE h2 ≫ homOfLE inf_le_left),
      op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
      hw_res p.1, hw_res p.2, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  choose d₀ hd₀ using hoverlap
  let d : ℕ := Finset.univ.sup d₀
  let k : ℕ := m + d
  let z (i : F) : Γ(tensorPowLeftMod L M k, (W i.1).1) :=
    mulPowModSection L d (W i.1).1 (L.obj.presheaf.map (W i.1).1.leTop.op s) (w i)
  have hcompat : TopCat.Presheaf.IsCompatible (tensorPowLeftMod L M k).presheaf
      (fun i : F ↦ (W i.1).1) z := by
    intro i j
    let O : X.Opens := (W i.1).1 ⊓ (W j.1).1
    have hkill : X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (f i) ^ d •
        ((tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_left).op (w i) -
          (tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_right).op (w j)) = 0 := by
      have hle : d₀ (i, j) ≤ d := Finset.le_sup (f := d₀) (Finset.mem_univ (i, j))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hd₀ (i, j), smul_zero]
    have hsO : L.obj.presheaf.map O.leTop.op s =
        X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (e i) := by
      have htop : L.obj.presheaf.map O.leTop.op s = L.obj.presheaf.map
          (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (L.obj.presheaf.map (W i.1).1.leTop.op s) := by
        rw [← Functor.map_comp_apply]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    change (tensorPowLeftMod L M k).presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (z i) =
      (tensorPowLeftMod L M k).presheaf.map (homOfLE (inf_le_right : O ≤ (W j.1).1)).op (z j)
    rw [← sub_eq_zero]; dsimp only [z]; rw [map_mulPowModSection, map_mulPowModSection,
      ← Functor.map_comp_apply L.obj.presheaf, ← Functor.map_comp_apply L.obj.presheaf,
      Subsingleton.elim ((W i.1).1.leTop.op ≫ (homOfLE (inf_le_left : O ≤ (W i.1).1)).op)
        O.leTop.op,
      Subsingleton.elim ((W j.1).1.leTop.op ≫ (homOfLE (inf_le_right : O ≤ (W j.1).1)).op)
        O.leTop.op,
      ← mulPowModSection_sub, hsO, mulPowModSection_smul, hkill, mulPowModSection_zero L M m d O _]
  let S_sheaf : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(tensorPowLeftMod L M k).presheaf, (tensorPowLeftMod L M k).isSheaf⟩
  obtain ⟨u, hu, -⟩ := S_sheaf.existsUnique_gluing' (fun i : F ↦ (W i.1).1) ⊤
    (fun i ↦ (W i.1).1.leTop) hFcov z hcompat
  refine ⟨k, u, TopCat.Sheaf.eq_of_locally_eq' S_sheaf
    (fun i : F ↦ (W i.1).1 ⊓ Us) Us (fun i ↦ homOfLE inf_le_right)
    (by rw [← iSup_inf_eq]; exact le_inf (le_top.trans hFcov) le_rfl) _ _ fun i ↦ ?_⟩
  change (tensorPowLeftMod L M k).presheaf.map (homOfLE inf_le_right).op _ =
    (tensorPowLeftMod L M k).presheaf.map (homOfLE inf_le_right).op _
  have hu_i : (tensorPowLeftMod L M k).presheaf.map
      (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
        ((tensorPowLeftMod L M k).presheaf.map Us.leTop.op u) =
      (tensorPowLeftMod L M k).presheaf.map
        (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (z i) := by
    rw [← hu i, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  rw [hu_i]; dsimp only [z]
  have hs_eq : L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op
      (L.obj.presheaf.map (W i.1).1.leTop.op s) = L.obj.presheaf.map
        (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op (L.obj.presheaf.map Us.leTop.op s) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  rw [map_mulPowModSection, hw_res i, hs_eq, ← map_mulPowModSection,
    mulPowModSection_tensorPowLeftModSection]

private lemma bijective_pullbackSections_ι {Y : Scheme.{u}} (P : Y.Modules) (U W : Y.Opens)
    (hWU : W ≤ U) : Function.Bijective (U.ι.pullbackSections P W) := by
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction U.ι)
    (Scheme.Modules.pullbackPushforwardAdjunction U.ι) P
  have h₁ : IsIso (((Scheme.Modules.restrictAdjunction U.ι).unit.app P).app W) :=
    Scheme.Modules.isIso_restrictAdjunction_unit_app_app U P hWU
  have h₃ : (U.ι.pullbackSections P W : Γ(P, W) → _) =
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app P).app (U.ι ⁻¹ᵁ W) ∘
        ((Scheme.Modules.restrictAdjunction U.ι).unit.app P).app W := by
    ext s
    rw [Scheme.Hom.pullbackSections_apply, ← hu]
    rfl
  rw [h₃]
  exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)

/-- Over an open `U` where a section `s ∈ Γ(L, U)` does not vanish, tensoring with `s` is
surjective on sections `Γ(M, U) → Γ(L ⊗ M, U)`. -/
private lemma surjective_tmulMod_of_le_nonvanishingLocus (L : InvertibleSheaf X) (M : X.Modules)
    {U : X.Opens} (s : Γ(L.obj, U)) (hU : U ≤ L.obj.nonvanishingLocus s) :
    Function.Surjective (fun t : Γ(M, U) ↦ tmulMod L.obj M U s t) := by
  let g := U.ι
  let V : U.toScheme.Opens := g ⁻¹ᵁ U
  let L' : U.toScheme.Modules := (Scheme.Modules.pullback g).obj L.obj
  let M' : U.toScheme.Modules := (Scheme.Modules.pullback g).obj M
  let s' : Γ(L', ⊤) := g.pullbackSectionsLE L.obj U ⊤ (by simp [g]) s
  let α : 𝟙_ U.toScheme.Modules ⟶ L' := L'.unitHomEquiv.symm (L'.sectionsEquivTop.symm s')
  have hα : IsIso α := TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (L'.sectionsEquivTop.symm s')
    fun Wop ↦ by
      induction Wop using Opposite.rec with | op W' => ?_
      rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
      let W : X.Opens := g ''ᵁ W'
      have hWU : W ≤ U := U.ι_image_le W'
      have hpre : g ⁻¹ᵁ W = W' := g.preimage_image_eq W'
      have hbij_X : Function.Bijective (fun r : Γ(X, W) ↦
          r • L.obj.presheaf.map (homOfLE hWU).op s) := by
        have h := (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 U)).mp hU W (homOfLE hWU)
        simpa only [Category.comp_id] using h
      have hbij_ring : Function.Bijective (g.app W) := by
        have : IsIso (g.app W) := g.isIso_app W (by simpa [g, Scheme.Opens.opensRange_ι] using hWU)
        exact ConcreteCategory.bijective_of_isIso (g.app W)
      have hbij_sec : Function.Bijective (g.pullbackSections L.obj W) :=
        bijective_pullbackSections_ι L.obj U W hWU
      have hcomm : ∀ r : Γ(X, W),
          g.pullbackSections L.obj W (r • L.obj.presheaf.map (homOfLE hWU).op s) =
            g.app W r • L'.presheaf.map (g ⁻¹ᵁ W).leTop.op s' := by
        intro r
        rw [map_smulₛₗ]
        congr 1
        have hleW : g ⁻¹ᵁ W ≤ g ⁻¹ᵁ U := (Opens.map g.base).monotone hWU
        rw [← g.pullbackSectionsLE_self L.obj W,
          g.pullbackSectionsLE_map L.obj U (g ⁻¹ᵁ W) hleW (homOfLE hWU) le_rfl s]
        dsimp only [s']
        rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 2
      have hbij_pre : Function.Bijective (fun r : Γ(U.toScheme, g ⁻¹ᵁ W) ↦
          r • L'.presheaf.map (g ⁻¹ᵁ W).leTop.op s') := by
        have hcomp : Function.Bijective
            ((fun r : Γ(U.toScheme, g ⁻¹ᵁ W) ↦ r • L'.presheaf.map (g ⁻¹ᵁ W).leTop.op s') ∘
              (g.app W)) := by
          convert hbij_sec.comp hbij_X using 1
          ext r
          exact (hcomm r).symm
        exact (Function.Bijective.of_comp_iff _ hbij_ring).mp hcomp
      exact hpre ▸ hbij_pre
  let e : M' ≅ L' ⊗ M' := (λ_ M').symm ≪≫ whiskerRightIso (asIso α) M'
  let F := Scheme.Modules.sectionsFunctor V
  have hlu_inv : F.map (λ_ M').inv =
      (λ_ (F.obj M')).inv ≫ (Functor.LaxMonoidal.ε F ▷ F.obj M') ≫
        Functor.LaxMonoidal.μ F (𝟙_ _) M' := by
    calc F.map (λ_ M').inv
        = (λ_ (F.obj M')).inv ≫ (λ_ (F.obj M')).hom ≫ F.map (λ_ M').inv := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (λ_ (F.obj M')).inv ≫
            ((Functor.LaxMonoidal.ε F ▷ F.obj M') ≫
              Functor.LaxMonoidal.μ F (𝟙_ _) M' ≫ F.map (λ_ M').hom) ≫
            F.map (λ_ M').inv := by
          rw [Functor.LaxMonoidal.left_unitality F M']
      _ = (λ_ (F.obj M')).inv ≫ (Functor.LaxMonoidal.ε F ▷ F.obj M') ≫
            Functor.LaxMonoidal.μ F (𝟙_ _) M' := by
          rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
  have he_hom : F.map e.hom =
      (λ_ (F.obj M')).inv ≫ ((Functor.LaxMonoidal.ε F ≫ F.map α) ▷ F.obj M') ≫
        Functor.LaxMonoidal.μ F L' M' := by
    change F.map ((λ_ M').inv ≫ (α ▷ M')) = _
    rw [Functor.map_comp, hlu_inv, Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_left, ← Category.assoc (Functor.LaxMonoidal.ε F ▷ _),
      ← MonoidalCategory.comp_whiskerRight]
  have hα1 : (Functor.LaxMonoidal.ε F ≫ F.map α) (1 : Γ(U.toScheme, V)) =
      g.pullbackSections L.obj U s := by
    change (F.map α) ((Functor.LaxMonoidal.ε F) (1 : Γ(U.toScheme, V))) = _
    rw [Scheme.Modules.sectionsFunctor_ε]
    change α.val.app (op V) (1 : Γ(U.toScheme, V)) = _
    have hstep := TauCeti.SheafOfModules.unitHomEquiv_symm_val_app
      (M := (L' : _root_.SheafOfModules U.toScheme.ringCatSheaf))
      (L'.sectionsEquivTop.symm s') (op V) 1
    rw [one_smul, PresheafOfModules.sections.eval,
      Scheme.Modules.sectionsEquivTop_symm_val] at hstep
    refine hstep.trans ?_
    dsimp only [s']
    rw [Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hV : V.leTop ≫ homOfLE (show ⊤ ≤ V by simp [V, g]) = 𝟙 V := Subsingleton.elim _ _
    rw [← op_comp, hV, op_id, CategoryTheory.Functor.map_id]
    rfl
  have he_eq : ∀ t : Γ(M, U),
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj M).app V
        (g.pullbackSections (L.obj ⊗ M) U (tmulMod L.obj M U s t)) =
      (F.map e.hom) (g.pullbackSections M U t) := by
    intro t
    change (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj M).app (g ⁻¹ᵁ U)
        (g.pullbackSections (L.obj ⊗ M) U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj M (s ⊗ₜ t))) = _
    rw [Scheme.Hom.δ_app_pullbackSections_μ g L.obj U M s t]
    have happly := ConcreteCategory.congr_hom he_hom (g.pullbackSections M U t)
    rw [happly]
    change _ = Functor.LaxMonoidal.μ F L' M'
      (((Functor.LaxMonoidal.ε F ≫ F.map α) (1 : Γ(U.toScheme, V))) ⊗ₜ[Γ(U.toScheme, V)]
        g.pullbackSections M U t)
    rw [hα1]
  have hbij_lhs : Function.Bijective
      (fun y : Γ(L.obj ⊗ M, U) ↦
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj M).app V
          (g.pullbackSections (L.obj ⊗ M) U y)) := by
    have : IsIso ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj M).app V) :=
      Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance V
    exact (ConcreteCategory.bijective_of_isIso _).comp
      (bijective_pullbackSections_ι (L.obj ⊗ M) U U le_rfl)
  have hbij_rhs : Function.Bijective
      (fun t : Γ(M, U) ↦ (F.map e.hom) (g.pullbackSections M U t)) :=
    (ConcreteCategory.bijective_of_isIso (F.mapIso e).hom).comp
      (bijective_pullbackSections_ι M U U le_rfl)
  have hfun : (fun y : Γ(L.obj ⊗ M, U) ↦
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj M).app V
          (g.pullbackSections (L.obj ⊗ M) U y)) ∘
      (fun t : Γ(M, U) ↦ tmulMod L.obj M U s t) =
      (fun t : Γ(M, U) ↦ (F.map e.hom) (g.pullbackSections M U t)) :=
    funext he_eq
  exact ((Function.Bijective.of_comp_iff' hbij_lhs _).mp (hfun.symm ▸ hbij_rhs)).2

private lemma surjective_tensorPowLeftModSection_of_le_nonvanishingLocus
    (L : InvertibleSheaf X) (M : X.Modules) {U : X.Opens} (s : Γ(L.obj, U))
    (hU : U ≤ L.obj.nonvanishingLocus s) :
    ∀ k : ℕ, Function.Surjective (fun t : Γ(M, U) ↦ tensorPowLeftModSection L M k U s t)
  | 0 => Function.surjective_id
  | k + 1 =>
    (surjective_tmulMod_of_le_nonvanishingLocus L (tensorPowLeftMod L M k) s hU).comp
      (surjective_tensorPowLeftModSection_of_le_nonvanishingLocus L M s hU k)

end TensorPowerSections

/-! ### 2. Epimorphism Criterion and Serre's Theorem A on Projective Space -/

section SerreTheoremA

/-- A morphism `φ : M ⟶ N` into a quasi-coherent `𝒪_X`-module `N` that is surjective on sections
over every chart of an affine open cover of `X` is an epimorphism. -/
private lemma epi_of_surjective_on_affine_cover {X : Scheme.{u}} {M N : X.Modules}
    [N.IsQuasicoherent] (φ : M ⟶ N) {ι : Type*} (U : ι → X.Opens)
    (hcov : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (hsurj : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  have : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf X).map φ) := by
    constructor
    intro W s x hx
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x)
    obtain ⟨f, hf, hxf⟩ := (haff i).exists_basicOpen_le (V := W ⊓ U i) ⟨x, hx, hxi⟩ hxi
    have hfW : X.basicOpen f ≤ W := hf.trans inf_le_left
    have hfU : X.basicOpen f ≤ U i := X.basicOpen_le f
    obtain ⟨m, t, ht⟩ := N.exists_pow_smul_eq_map (haff i) f rfl hfU
      (N.presheaf.map (homOfLE hfW).op s)
    obtain ⟨a, ha⟩ := hsurj i t
    obtain ⟨u, hu⟩ : IsUnit (X.presheaf.map (homOfLE hfU).op f ^ m) :=
      (X.toRingedSpace.isUnit_res_basicOpen f).pow m
    refine ⟨X.basicOpen f, homOfLE hfW,
      ⟨(u⁻¹ : (Γ(X, X.basicOpen f))ˣ).1 • M.presheaf.map (homOfLE hfU).op a, ?_⟩, hxf⟩
    change φ.app (X.basicOpen f)
        ((u⁻¹ : (Γ(X, X.basicOpen f))ˣ).1 • M.presheaf.map (homOfLE hfU).op a) =
      N.presheaf.map (homOfLE hfW).op s
    rw [Scheme.Modules.Hom.app_smul]
    have hnat : φ.app (X.basicOpen f) (M.presheaf.map (homOfLE hfU).op a) =
        N.presheaf.map (homOfLE hfU).op (φ.app (U i) a) :=
      NatTrans.naturality_apply φ.mapPresheaf (homOfLE hfU).op a
    rw [hnat, ha, ← ht, ← hu, smul_smul, Units.inv_mul, one_smul]
  exact (Scheme.Modules.toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- **Finite global generation of `L^{⊗ k} ⊗ M`**: given a finite affine nonvanishing cover
`X_{s_i}` of a quasi-compact quasi-separated scheme `X` and a quasi-coherent finite-type
`𝒪_X`-module `M`, there exist `k : ℕ`, a finite type `I : Type u`, and an epimorphism
`𝒪_X^I ↠ tensorPowLeftMod L M k`. -/
private theorem exists_epi_free_tensorPowLeftMod {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    {ι : Type u} [Finite ι] (s : ι → Γ(L.obj, ⊤))
    (hcov : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (haff : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i))) :
    ∃ (k : ℕ) (I : Type u) (_ : Fintype I)
      (ψ : (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⟶
        tensorPowLeftMod L M k),
      Epi ψ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let U (i : ι) : X.Opens := L.obj.nonvanishingLocus (s i)
  have hfin (i : ι) : Module.Finite Γ(X, U i) Γ(M, U i) :=
    M.finite_sections_of_isAffineOpen (U i) (haff i)
  have hfg (i : ι) : ∃ G : Finset Γ(M, U i),
      Submodule.span Γ(X, U i) (G : Set Γ(M, U i)) = ⊤ :=
    (hfin i).fg_top
  choose G hG using hfg
  let I : Type u := Σ i : ι, G i
  have hext (p : I) : ∃ (kp : ℕ) (u₀ : Γ(tensorPowLeftMod L M kp, ⊤)),
      (tensorPowLeftMod L M kp).presheaf.map (U p.1).leTop.op u₀ =
        tensorPowLeftModSection L M kp (U p.1)
          (L.obj.presheaf.map (U p.1).leTop.op (s p.1)) p.2.1 :=
    exists_tensorPowLeftModSection_eq L M (s p.1) p.2.1
  choose kp u₀ hu₀ using hext
  let k : ℕ := Finset.univ.sup kp
  have hkp_le (p : I) : kp p ≤ k := Finset.le_sup (f := kp) (Finset.mem_univ p)
  let extSec (p : I) : Γ(tensorPowLeftMod L M k, ⊤) :=
    (Scheme.Modules.sectionsLinearEquiv
      (eqToIso (congrArg (tensorPowLeftMod L M) (Nat.add_sub_of_le (hkp_le p)))) ⊤)
      (mulPowModSection L (k - kp p) ⊤ (s p.1) (u₀ p))
  have hextSec_res (p : I) :
      (tensorPowLeftMod L M k).presheaf.map (U p.1).leTop.op (extSec p) =
        tensorPowLeftModSection L M k (U p.1)
          (L.obj.presheaf.map (U p.1).leTop.op (s p.1)) p.2.1 := by
    have hq_eq : kp p + (k - kp p) = k := Nat.add_sub_of_le (hkp_le p)
    have hstep : (tensorPowLeftMod L M (kp p + (k - kp p))).presheaf.map (U p.1).leTop.op
        (mulPowModSection L (k - kp p) ⊤ (s p.1) (u₀ p)) =
        tensorPowLeftModSection L M (kp p + (k - kp p)) (U p.1)
          (L.obj.presheaf.map (U p.1).leTop.op (s p.1)) p.2.1 := by
      rw [map_mulPowModSection, hu₀ p, mulPowModSection_tensorPowLeftModSection]
    have hcast : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂) (x : Γ(tensorPowLeftMod L M q₁, ⊤)),
        (tensorPowLeftMod L M q₂).presheaf.map (U p.1).leTop.op
          ((Scheme.Modules.sectionsLinearEquiv
            (eqToIso (congrArg (tensorPowLeftMod L M) hq)) ⊤) x) =
        (Scheme.Modules.sectionsLinearEquiv
          (eqToIso (congrArg (tensorPowLeftMod L M) hq)) (U p.1))
          ((tensorPowLeftMod L M q₁).presheaf.map (U p.1).leTop.op x) := by
      rintro q₁ _ rfl x; simp
    have hcast_sec : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂),
        (Scheme.Modules.sectionsLinearEquiv
          (eqToIso (congrArg (tensorPowLeftMod L M) hq)) (U p.1))
          (tensorPowLeftModSection L M q₁ (U p.1)
            (L.obj.presheaf.map (U p.1).leTop.op (s p.1)) p.2.1) =
        tensorPowLeftModSection L M q₂ (U p.1)
          (L.obj.presheaf.map (U p.1).leTop.op (s p.1)) p.2.1 := by
      rintro q₁ _ rfl; simp
    dsimp only [extSec]
    rw [hcast _ _ hq_eq, hstep, hcast_sec _ _ hq_eq]
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  let ψ : F ⟶ tensorPowLeftMod L M k :=
    (tensorPowLeftMod L M k).freeHomEquiv.symm fun p ↦
      (tensorPowLeftMod L M k).sectionsEquivTop.symm (extSec p)
  have : (tensorPowLeftMod L M k).IsQuasicoherent := isQuasicoherent_tensorPowLeftMod L M k
  refine ⟨k, I, inferInstance, ψ, epi_of_surjective_on_affine_cover ψ U hcov haff fun i y ↦ ?_⟩
  have hUi_le : U i ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map (U i).leTop.op (s i)) := by
    rw [Scheme.Modules.nonvanishingLocus_map, inf_idem]
  obtain ⟨t, rfl⟩ := surjective_tensorPowLeftModSection_of_le_nonvanishingLocus L M
    (L.obj.presheaf.map (U i).leTop.op (s i)) hUi_le k y
  dsimp only
  have ht : t ∈ Submodule.span Γ(X, U i) (G i : Set Γ(M, U i)) := hG i ▸ Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem g hg =>
    let p : I := ⟨i, ⟨g, hg⟩⟩
    refine ⟨(SheafOfModules.freeSection (R := X.ringCatSheaf) p).eval (op (U i)), ?_⟩
    have hfree : SheafOfModules.sectionsMap ψ
        (SheafOfModules.freeSection (R := X.ringCatSheaf) p) =
        (tensorPowLeftMod L M k).sectionsEquivTop.symm (extSec p) := by
      have h1 : SheafOfModules.sectionsMap ψ
          (SheafOfModules.freeSection (R := X.ringCatSheaf) p) =
          (tensorPowLeftMod L M k).freeHomEquiv ψ p :=
        (SheafOfModules.freeHomEquiv_apply (M := tensorPowLeftMod L M k) ψ p).symm
      rw [h1, Equiv.apply_symm_apply]
    have hev := congrArg (fun σ : (tensorPowLeftMod L M k).sections ↦ σ.eval (op (U i))) hfree
    change ψ.app (U i) ((SheafOfModules.freeSection (R := X.ringCatSheaf) p).eval (op (U i))) =
      ((tensorPowLeftMod L M k).sectionsEquivTop.symm (extSec p)).eval (op (U i)) at hev
    rw [hev, PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
    exact hextSec_res p
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero]
    have h0 : (0 : Γ(M, U i)) = (0 : Γ(X, U i)) • (0 : Γ(M, U i)) := (zero_smul _ _).symm
    rw [h0, tensorPowLeftModSection_smul_right, zero_smul]
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    obtain ⟨a₁, ha₁⟩ := hx₁
    obtain ⟨a₂, ha₂⟩ := hx₂
    refine ⟨a₁ + a₂, ?_⟩
    rw [map_add, ha₁, ha₂]
    clear ha₁ ha₂ a₁ a₂
    induction k with
    | zero => rfl
    | succ k' ih =>
      change tmulMod L.obj (tensorPowLeftMod L M k') (U i) _ _ +
          tmulMod L.obj (tensorPowLeftMod L M k') (U i) _ _ =
        tmulMod L.obj (tensorPowLeftMod L M k') (U i) _ _
      rw [← ih, tmulMod_add_right]
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨r • a, ?_⟩
    rw [Scheme.Modules.Hom.app_smul, ha, tensorPowLeftModSection_smul_right]

section ProjectiveSpaceSerreA

private lemma hasWeakSheafify_over_scheme (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  inferInstance

private lemma wEqualsLocallyBijective_over_scheme (X : Scheme.{u}) (U : X.Opens) :
    ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

private lemma isRightAdjoint_sheafToPresheaf_over_scheme (X : Scheme.{u}) (U : X.Opens) :
    (sheafToPresheaf ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}).IsRightAdjoint :=
  inferInstance

local instance (priority := high) instHasWeakSheafifyOverScheme (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  hasWeakSheafify_over_scheme X U

local instance (priority := high) instWEqualsLocallyBijectiveOverScheme
    (X : Scheme.{u}) (U : X.Opens) :
    ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective_over_scheme X U

local instance (priority := high) instIsRightAdjointSheafToPresheafOverScheme
    (X : Scheme.{u}) (U : X.Opens) :
    (sheafToPresheaf ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}).IsRightAdjoint :=
  isRightAdjoint_sheafToPresheaf_over_scheme X U

private lemma exists_epi_free_tensor_of_epi {X : Scheme.{u}}
    {A E N : X.Modules} (Lneg : InvertibleSheaf X) (I : Type u)
    (ψ : (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⟶ A) (hψ : Epi ψ)
    (e₁ : A ≅ E) (e₂ : E ⊗ Lneg.obj ≅ N) :
    ∃ (φ : (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⊗ Lneg.obj ⟶ N),
      Epi φ := by
  let ψ' : (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⟶ E := ψ ≫ e₁.hom
  have hψ' : Epi ψ' :=
    @epi_comp X.Modules _ _ _ _ ψ hψ e₁.hom
      (@IsIso.epi_of_iso X.Modules _ _ _ e₁.hom (Iso.isIso_hom e₁))
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι ψ') ψ' (kernel.condition ψ')
  have hS : S.ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel ψ'))
      (equalizer.ι_mono (C := X.Modules)) hψ'
  have hEpiRight : Epi (ψ' ▷ Lneg.obj) :=
    (@Scheme.Modules.shortExact_map_tensorRight X Lneg.obj
      (isLocallyFree_invertibleObj Lneg) (isFiniteType_invertibleObj Lneg) S hS).epi_g
  exact ⟨(ψ' ▷ Lneg.obj) ≫ e₂.hom,
    @epi_comp X.Modules _ _ _ _ (ψ' ▷ Lneg.obj) hEpiRight e₂.hom
      (@IsIso.epi_of_iso X.Modules _ _ _ e₂.hom (Iso.isIso_hom e₂))⟩

private theorem exists_epi_free_tensor_of_cover {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    {ι : Type u} [Finite ι] (s : ι → Γ(L.obj, ⊤))
    (hcov : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (haff : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (tw : ℤ → InvertibleSheaf X)
    (he₁ : ∀ k : ℕ, tensorPowLeftMod L M k ≅ M ⊗ (tw (k : ℤ)).obj)
    (he₂ : ∀ k : ℕ, (M ⊗ (tw (k : ℤ)).obj) ⊗ (tw (-(k : ℤ))).obj ≅ M) :
    ∃ (k : ℕ) (I : Type u) (_ : Fintype I)
      (φ : (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⊗
        (tw (-(k : ℤ))).obj ⟶ M),
      Epi φ := by
  obtain ⟨k, I, hIfin, ψ, hψ⟩ := exists_epi_free_tensorPowLeftMod L M s hcov haff
  obtain ⟨φ, hφ⟩ := exists_epi_free_tensor_of_epi (tw (-(k : ℤ))) I ψ hψ (he₁ k) (he₂ k)
  exact ⟨k, I, hIfin, φ, hφ⟩

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)

private def twistingSheafAddIso (a b : ℤ) :
    Proj.twistingSheaf 𝒜 a ⊗ Proj.twistingSheaf 𝒜 b ≅ Proj.twistingSheaf 𝒜 (a + b) :=
  Proj.twistingSheafMonoidalIso (_root_.SymmetricAlgebra.ι R (Fin (n + 1) → R))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (n + 1) → R))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 1) → R) id (by simp)) a b

private def twistingSheafZeroIsoUnit :
    Proj.twistingSheaf 𝒜 0 ≅ 𝟙_ (Proj 𝒜).Modules :=
  (Proj.unitIsoTwistingSheafZero 𝒜).symm

private def tensorPowLeftModIsoTensorTwistingSheaf (N : (Proj 𝒜).Modules) :
    (k : ℕ) → tensorPowLeftMod ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ N k ≅
      N ⊗ Proj.twistingSheaf 𝒜 (k : ℤ)
  | 0 => (ρ_ N).symm ≪≫ whiskerLeftIso N (twistingSheafZeroIsoUnit R n).symm
  | k + 1 =>
    whiskerLeftIso (Proj.twistingSheaf 𝒜 1) (tensorPowLeftModIsoTensorTwistingSheaf N k) ≪≫
      (α_ (Proj.twistingSheaf 𝒜 1) N (Proj.twistingSheaf 𝒜 (k : ℤ))).symm ≪≫
      whiskerRightIso (β_ (Proj.twistingSheaf 𝒜 1) N) (Proj.twistingSheaf 𝒜 (k : ℤ)) ≪≫
      α_ N (Proj.twistingSheaf 𝒜 1) (Proj.twistingSheaf 𝒜 (k : ℤ)) ≪≫
      whiskerLeftIso N (twistingSheafAddIso R n 1 (k : ℤ) ≪≫
        eqToIso (congrArg (Proj.twistingSheaf 𝒜) (by push_cast; ring)))

private def twistingSheafTensorNegIso (N : (Proj 𝒜).Modules) (k : ℕ) :
    (N ⊗ Proj.twistingSheaf 𝒜 (k : ℤ)) ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ)) ≅ N :=
  α_ N (Proj.twistingSheaf 𝒜 (k : ℤ)) (Proj.twistingSheaf 𝒜 (-(k : ℤ))) ≪≫
    whiskerLeftIso N (twistingSheafAddIso R n (k : ℤ) (-(k : ℤ)) ≪≫
      eqToIso (congrArg (Proj.twistingSheaf 𝒜) (add_neg_cancel (k : ℤ))) ≪≫
      twistingSheafZeroIsoUnit R n) ≪≫ ρ_ N

private lemma exists_nonvanishing_affine_cover_proj :
    ∃ (s : ULift.{u} (Fin (n + 1)) → Γ(Proj.twistingSheaf 𝒜 1, ⊤)),
      (⨆ i, (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i) = ⊤) ∧
      (∀ i, IsAffineOpen ((Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i))) ∧
      CompactSpace (Proj 𝒜) ∧ QuasiSeparatedSpace (Proj 𝒜) := by
  let b := Pi.basisFun R (Fin (n + 1))
  let x (i : ULift.{u} (Fin (n + 1))) : _root_.SymmetricAlgebra R (Fin (n + 1) → R) :=
    _root_.SymmetricAlgebra.ι R (Fin (n + 1) → R) (b i.down)
  have hx_mem (i : ULift.{u} (Fin (n + 1))) : x i ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (n + 1) → R) (b i.down)
  let s (i : ULift.{u} (Fin (n + 1))) : Γ(Proj.twistingSheaf 𝒜 1, ⊤) :=
    Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨x i, hx_mem i⟩
  have hcov_all := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 1) → R) id (by simp)
  have hloc (i : ULift.{u} (Fin (n + 1))) :
      (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i) = Proj.basicOpen 𝒜 (x i) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (_root_.SymmetricAlgebra.ι R (Fin (n + 1) → R))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (n + 1) → R))
      hcov_all 1 ⟨x i, hx_mem i⟩
  have hcov : ⨆ i : ULift.{u} (Fin (n + 1)),
      (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i) = ⊤ := by
    simp only [hloc]
    have hbase := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 1) → R) b b.span_eq
    refine top_unique fun y _ ↦ ?_
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hbase.symm ▸ Opens.mem_top y)
    exact Opens.mem_iSup.mpr ⟨ULift.up j, hj⟩
  have haff (i : ULift.{u} (Fin (n + 1))) :
      IsAffineOpen ((Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i)) := by
    rw [hloc i]
    exact Proj.isAffineOpen_basicOpen 𝒜 (x i) (hx_mem i) Nat.one_pos
  have hcomp : CompactSpace (Proj 𝒜) := by
    rw [← isCompact_univ_iff]
    have huniv : (⋃ i : ULift.{u} (Fin (n + 1)),
        ((Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i) : Set (Proj 𝒜))) = Set.univ := by
      rw [← Opens.coe_iSup, hcov, Opens.coe_top]
    rw [← huniv]
    exact isCompact_iUnion fun i ↦ (haff i).isCompact
  have hqs : QuasiSeparatedSpace (Proj 𝒜) :=
    (quasiSeparated_iff_quasiSeparatedSpace (Proj.toSpecCoeff 𝒜)).mp inferInstance
  exact ⟨s, hcov, haff, hcomp, hqs⟩

/-- **Serre's Theorem A on projective space**: every quasi-coherent finite-type module `N` on
`ℙ^n_R = Proj (Sym_R (Fin (n + 1) → R))` admits an epimorphism
`𝒪_ℙ(-k)^I ↠ N` for some `k : ℕ` and finite type `I : Type u`. -/
private theorem exists_epi_free_tensor_twistingSheaf_neg (N : (Proj 𝒜).Modules)
    [N.IsQuasicoherent] [N.IsFiniteType] :
    ∃ (k : ℕ) (I : Type u) (_ : Fintype I)
      (φ : (SheafOfModules.free (R := (Proj 𝒜).ringCatSheaf) I : (Proj 𝒜).Modules) ⊗
        Proj.twistingSheaf 𝒜 (-(k : ℤ)) ⟶ N),
      Epi φ := by
  obtain ⟨s, hcov, haff, hcomp, hqs⟩ := exists_nonvanishing_affine_cover_proj R n
  exact @exists_epi_free_tensor_of_cover (Proj 𝒜) hcomp hqs
    ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ N _ _ _ _ s hcov haff
    (fun m ↦ ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩)
    (tensorPowLeftModIsoTensorTwistingSheaf R n N)
    (twistingSheafTensorNegIso R n N)

end ProjectiveSpaceSerreA

end SerreTheoremA

/-! ### 3. Serre Vanishing on Projective Space by Descending Induction on `q` -/

section ProjectiveSpaceSerreVanishing

local instance (priority := high) instHasWeakSheafifyOverScheme₂ (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  hasWeakSheafify_over_scheme X U

local instance (priority := high) instWEqualsLocallyBijectiveOverScheme₂
    (X : Scheme.{u}) (U : X.Opens) :
    ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective_over_scheme X U

local instance (priority := high) instIsRightAdjointSheafToPresheafOverScheme₂
    (X : Scheme.{u}) (U : X.Opens) :
    (sheafToPresheaf ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}).IsRightAdjoint :=
  isRightAdjoint_sheafToPresheaf_over_scheme X U

private lemma subsingleton_cohomology_free_tensor {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (I : Type u) [Finite I] (E : X.Modules) (q : ℕ) (hE : Subsingleton (Cohomology E q)) :
    Subsingleton (Cohomology
      ((SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⊗ E) q) := by
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  obtain ⟨r, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  let FE : X.Modules := F ⊗ E
  let e₁ : F ≅ ⨁ (fun _ : I ↦ (𝟙_ X.Modules)) :=
    (TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) I).symm
  let e₂ : F ≅ ⨁ (fun _ : Fin r ↦ (𝟙_ X.Modules)) :=
    e₁ ≪≫ biproduct.whiskerEquiv (f := fun _ : I ↦ (𝟙_ X.Modules))
      (g := fun _ : Fin r ↦ (𝟙_ X.Modules)) eI fun _ ↦ Iso.refl _
  let eAll : FE ≅ ⨁ (fun _ : Fin r ↦ E) :=
    whiskerRightIso e₂ E ≪≫ rightDistributor _ E ≪≫ biproduct.mapIso fun _ ↦ λ_ E
  refine (subsingleton_cohomology_congr eAll q).mpr ?_
  let eBip := Scheme.Modules.cohomologyBiproductLinearEquiv R (fun _ : Fin r ↦ E) q
  exact eBip.toEquiv.subsingleton_congr.mpr (@Pi.instSubsingleton _ _ fun _ ↦ hE)

private lemma subsingleton_cohomology_free_tensor_tensor {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (I : Type u) [Finite I] {A B C : X.Modules} (e : A ⊗ B ≅ C) (q : ℕ)
    (hC : Subsingleton (Cohomology C q)) :
    Subsingleton (Cohomology
      (((SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⊗ A) ⊗ B) q) := by
  refine (subsingleton_cohomology_congr (α_ _ A B ≪≫ whiskerLeftIso _ e) q).mpr ?_
  exact subsingleton_cohomology_free_tensor (R := R) I C q hC

private lemma isCoherent_kernel_free_tensor {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : Type u) [Finite I] (Lneg : InvertibleSheaf X) (N : X.Modules) [hN : N.IsCoherent]
    (φ : (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⊗ Lneg.obj ⟶ N)
    (hφ : Epi φ) :
    (kernel (C := X.Modules) φ).IsCoherent := by
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  have hF_fp : F.IsFinitePresentation :=
    inferInstanceAs (SheafOfModules.free (R := X.ringCatSheaf) I).IsFinitePresentation
  have hF_coh : F.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian F).mpr hF_fp
  have hLneg_fp : Lneg.obj.IsFinitePresentation := isFinitePresentation_invertibleObj Lneg
  have hFL_coh : (F ⊗ Lneg.obj).IsCoherent :=
    @Scheme.Modules.isCoherent_tensorObj_of_left X F Lneg.obj hF_coh hLneg_fp
  exact @Scheme.Modules.isCoherent_kernel_of_epi_of_isFinitePresentation X (F ⊗ Lneg.obj) N
    φ hφ hFL_coh hN.toIsFinitePresentation

private lemma subsingleton_cohomology_of_epi_twist {X : Scheme.{u}}
    {M N : X.Modules} (φ : M ⟶ N) (hφ : Epi φ) (Lm : InvertibleSheaf X) (q : ℕ)
    (hX₂ : Subsingleton (Cohomology (M ⊗ Lm.obj) q))
    (hX₁ : Subsingleton (Cohomology ((kernel (C := X.Modules) φ) ⊗ Lm.obj) (q + 1))) :
    Subsingleton (Cohomology (N ⊗ Lm.obj) q) := by
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel φ))
      (show Mono (kernel.ι φ) from inferInstance) hφ
  have hSm : (S.map (tensorRight Lm.obj)).ShortExact :=
    @Scheme.Modules.shortExact_map_tensorRight X Lm.obj
      (isLocallyFree_invertibleObj Lm) (isFiniteType_invertibleObj Lm) S hS
  exact Scheme.Modules.subsingleton_cohomology_X₃ hSm q (q + 1) rfl hX₂ hX₁

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)

private lemma serre_vanishing_projSymmetricAlgebra_aux :
    ∀ d : ℕ, ∀ (N : (Proj 𝒜).Modules), N.IsCoherent →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, n + 1 - d ≤ q → 0 < q →
        Subsingleton (Cohomology (N ⊗ Proj.twistingSheaf 𝒜 m) q)
  | 0 => fun N hN ↦ by
      have : N.IsQuasicoherent := hN.toIsQuasicoherent
      refine ⟨0, fun m _ q hq _ ↦ ?_⟩
      have : (Proj.twistingSheaf 𝒜 m).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf 𝒜 m
      exact (Pi.basisFun R (Fin (n + 1))).subsingleton_cohomology_proj_of_card_le
        (N ⊗ Proj.twistingSheaf 𝒜 m) q (by simpa using hq)
  | d + 1 => fun N hN ↦ by
      let P := Proj 𝒜
      have : N.IsQuasicoherent := hN.toIsQuasicoherent
      have : N.IsFiniteType := hN.toIsFiniteType
      obtain ⟨k, I, hIfin, φ, hφ⟩ :=
        @exists_epi_free_tensor_twistingSheaf_neg R _ n N hN.toIsQuasicoherent hN.toIsFiniteType
      let Lneg : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 (-(k : ℤ)), inferInstance⟩
      let K : P.Modules := kernel (C := P.Modules) φ
      have hK_coh : K.IsCoherent :=
        @isCoherent_kernel_free_tensor P inferInstance I (@Finite.of_fintype I hIfin) Lneg N hN φ hφ
      obtain ⟨mK, hmK⟩ := serre_vanishing_projSymmetricAlgebra_aux d K hK_coh
      refine ⟨max mK ((k : ℤ) - n), fun m hm q hq hq_pos ↦ ?_⟩
      let Lm : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩
      have hsub : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (m - (k : ℤ))) q) :=
        (Pi.basisFun R (Fin (n + 1))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (m := m - (k : ℤ))
          (by
            have := (le_max_right mK ((k : ℤ) - n)).trans hm
            simpa using (by omega : -(n + 1 : ℤ) < m - k))
          hq_pos
      have hX₂ : Subsingleton (Cohomology
          (((SheafOfModules.free (R := P.ringCatSheaf) I : P.Modules) ⊗ Lneg.obj) ⊗ Lm.obj) q) :=
        @subsingleton_cohomology_free_tensor_tensor R _ P _ I (@Finite.of_fintype I hIfin) _ _ _
          (twistingSheafAddIso R n (-(k : ℤ)) m ≪≫
            eqToIso (congrArg (Proj.twistingSheaf 𝒜) (by ring))) q hsub
      have hX₁ : Subsingleton (Cohomology (K ⊗ Lm.obj) (q + 1)) :=
        hmK m ((le_max_left mK ((k : ℤ) - n)).trans hm) (q + 1) (by omega) (Nat.succ_pos q)
      exact subsingleton_cohomology_of_epi_twist φ hφ Lm q hX₂ hX₁

/-- **Serre vanishing on projective space `ℙ^n_R = Proj (Sym_R (Fin (n + 1) → R))`**: for any
Noetherian ring `R`, `n : ℕ`, and coherent module `N` on `ℙ^n_R`, there exists `m₀ : ℤ` such that
`H^q(ℙ^n_R, N ⊗ 𝒪(m)) = 0` for all `m ≥ m₀` and all `q > 0`. -/
private theorem serre_vanishing_projSymmetricAlgebra (N : (Proj 𝒜).Modules) [hN : N.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (N ⊗ Proj.twistingSheaf 𝒜 m) q) := by
  obtain ⟨m₀, hm₀⟩ := serre_vanishing_projSymmetricAlgebra_aux R n n N hN
  refine ⟨m₀, fun m hm q hq ↦ hm₀ m hm q (by omega) hq⟩

end ProjectiveSpaceSerreVanishing

/-! ### 4. Reduction from Proper Schemes with Ample Line Bundles -/

/-- **Serre's vanishing theorem** (under standard Lean axioms): for a Noetherian commutative ring
`R`, a proper
`R`-scheme `X`, an ample invertible sheaf `L` on `X`, and a coherent `𝒪_X`-module `M`, there exists
`m₀ : ℤ` such that `H^q(X, M ⊗ L^{⊗ m}) = 0` for all `m ≥ m₀` and all `q > 0`. -/
theorem serre_vanishing_proof {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (M ⊗ (L.zpow m).obj) q) := by
  obtain ⟨d, hd, hva⟩ := hL.exists_forall_ge_npow_isVeryAmple R
  obtain ⟨n, i, hi, hio, ⟨ei⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mp (hva d le_rfl)
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  let P := Proj 𝒜
  let eP : P ≅ projectiveSpace R n :=
    projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  let f : X ⟶ P := i ≫ eP.inv
  have : IsClosedImmersion f := inferInstance
  have : IsLocallyNoetherian P := inferInstance
  let O1 : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  have hmk_f : LineBundleClass.mk L ^ d = LineBundleClass.pullback f (LineBundleClass.mk O1) := by
    have h1 : LineBundleClass.mk (L.npow d) =
        LineBundleClass.mk ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨ei⟩
    rw [InvertibleSheaf.mk_npow, ← LineBundleClass.pullback_mk] at h1
    rw [h1, projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_comp]
    rfl
  have hcov_all := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 1) → R) id (by simp)
  have hmk_Ok (k : ℤ) :
      LineBundleClass.mk (L.zpow (k * d)) =
        LineBundleClass.pullback f
          (LineBundleClass.mk
            (⟨Proj.twistingSheaf 𝒜 k, inferInstance⟩ : InvertibleSheaf P)) := by
    rw [InvertibleSheaf.mk_zpow, mul_comm, zpow_mul, zpow_natCast, hmk_f,
      ← LineBundleClass.pullbackHom_apply, ← map_zpow, LineBundleClass.pullbackHom_apply,
      Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι R (Fin (n + 1) → R))
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (n + 1) → R)) hcov_all k]
  let Mj (j : Fin d) : X.Modules := M ⊗ (L.zpow (j : ℤ)).obj
  have hMj_coh (j : Fin d) : (Mj j).IsCoherent :=
    have : (L.zpow (j : ℤ)).obj.IsFinitePresentation :=
      isFinitePresentation_invertibleObj (L.zpow (j : ℤ))
    Scheme.Modules.isCoherent_tensorObj_of_left M (L.zpow (j : ℤ)).obj
  let Nj (j : Fin d) : P.Modules := (Scheme.Modules.pushforward f).obj (Mj j)
  have hNj_coh (j : Fin d) : (Nj j).IsCoherent :=
    have : (Mj j).IsCoherent := hMj_coh j
    Scheme.Modules.isCoherent_pushforward_of_isFinite f (Mj j)
  have hvan (j : Fin d) :
      ∃ K : ℤ, ∀ k : ℤ, K ≤ k → ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology (Nj j ⊗ Proj.twistingSheaf 𝒜 k) q) :=
    have : (Nj j).IsCoherent := hNj_coh j
    serre_vanishing_projSymmetricAlgebra R n (Nj j)
  choose K hK using hvan
  have hd_pos : 0 < d := hd
  let j0 : Fin d := ⟨0, hd_pos⟩
  let K₀ : ℤ := Finset.univ.sup' ⟨j0, Finset.mem_univ j0⟩ K
  refine ⟨K₀ * d, fun m hm q hq ↦ ?_⟩
  let k : ℤ := m / (d : ℤ)
  let r : ℤ := m % (d : ℤ)
  have hdZ_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hdZ_pos)
  have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos m hdZ_pos
  let j : Fin d := ⟨r.toNat, by omega⟩
  have hj_cast : (j : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hm_eq : m = (j : ℤ) + k * d := by
    have hdiv := Int.mul_ediv_add_emod m (d : ℤ)
    change (d : ℤ) * k + r = m at hdiv
    rw [hj_cast]
    linarith
  have hk_ge : K j ≤ k := by
    have hK_le : K j ≤ K₀ := Finset.le_sup' K (Finset.mem_univ j)
    have hK0_le : K₀ ≤ k := (Int.le_ediv_iff_mul_le hdZ_pos).mpr hm
    exact hK_le.trans hK0_le
  let Ek : FiniteLocallyFreeSheaf P :=
    ⟨Proj.twistingSheaf 𝒜 k,
      let L_k : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 k, inferInstance⟩
      ⟨isLocallyFree_invertibleObj L_k, isFinitePresentation_invertibleObj L_k⟩⟩
  have hmk_split : LineBundleClass.mk (L.zpow m) =
      LineBundleClass.mk (InvertibleSheaf.tensorProduct (L.zpow (j : ℤ)) (L.zpow (k * d))) := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
      InvertibleSheaf.mk_zpow, ← zpow_add, hm_eq]
  obtain ⟨eSplit⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_split
  let Ok : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 k, inferInstance⟩
  have hmk_pb : LineBundleClass.mk (L.zpow (k * d)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback f).obj Ok) := by
    rw [← LineBundleClass.pullback_mk]
    exact hmk_Ok k
  obtain ⟨ePb⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_pb
  let ePb' : (L.zpow (k * d)).obj ≅ ((FiniteLocallyFreeSheaf.pullback f).obj Ek).obj :=
    ePb ≪≫ eqToIso (InvertibleSheaf.pullback_obj_obj f Ok) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f Ek).symm
  let eX : M ⊗ (L.zpow m).obj ≅ ((FiniteLocallyFreeSheaf.pullback f).obj Ek).obj ⊗ Mj j :=
    whiskerLeftIso M (eSplit ≪≫ InvertibleSheaf.tensorProductObjIso _ _ ≪≫
        whiskerLeftIso (L.zpow (j : ℤ)).obj ePb') ≪≫
      (α_ M (L.zpow (j : ℤ)).obj _).symm ≪≫
      β_ (Mj j) ((FiniteLocallyFreeSheaf.pullback f).obj Ek).obj
  refine (subsingleton_cohomology_congr eX q).mpr ?_
  have hPushIso := cohomologyPushforwardIso f
    (((FiniteLocallyFreeSheaf.pullback f).obj Ek).obj ⊗ Mj j) q
  refine hPushIso.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp ?_
  let eProj : (Scheme.Modules.pushforward f).obj
        (((FiniteLocallyFreeSheaf.pullback f).obj Ek).obj ⊗ Mj j) ≅
      Nj j ⊗ Proj.twistingSheaf 𝒜 k :=
    ((FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f Ek).app (Mj j)).symm ≪≫
      β_ Ek.obj (Nj j)
  exact (subsingleton_cohomology_congr eProj q).mpr (hK j k hk_ge q hq)

end AlgebraicGeometry.SerreVanishingProof

end
