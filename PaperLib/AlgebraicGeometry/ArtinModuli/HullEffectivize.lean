module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HullSequence

/-!
# Effectivization of Schlessinger's Hull Sequence over the Limit Ring

Given a `SchlessingerHullSeq 𝒳 x₀` over `S = MvPowerSeries (Fin H.d) H.C.ring`, this module
constructs multi-step transition isomorphisms along the descending ideal chain `I_0 ≥ I_1 ≥ ...`,
forms the complete Noetherian local limit ring `H.hullRing = S ⧸ ⨅ n, H.I n` with Chevalley
cofinality, and effectivizes the formal deformation tower under
`[HasEffectiveFormalDeformations 𝒳]`.

## Main declarations

- `TauCeti.AlgebraicGeometry.mapIdIso`, `TauCeti.AlgebraicGeometry.mcIso_pentagon_inv`:
  identity-coherence isomorphism and inverse pentagon coherence for scheme pseudofunctors.
- `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.quotHom`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.transBetween`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.transBetween_comp`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.transBetween_framing`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.quotHom_map_deformClass`:
  multi-step quotient morphisms and coherent multi-step transition isomorphisms along
  `I_0 ≥ I_1 ≥ ...`.
- `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.limitIdeal`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.hullRing`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.isLocalRing_hullRing`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.isAdicComplete_hullRing`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.hullAug`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.toArtin`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.toArtinSpec`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.exists_chevalley_le`:
  the complete Noetherian local limit ring `S ⧸ ⨅ n, H.I n`, its residue augmentation, canonical
  Artinian quotient maps, and Chevalley cofinality.
- `TauCeti.AlgebraicGeometry.exists_effective_hullObj`: under `[HasEffectiveFormalDeformations 𝒳]`,
  produces an effective object `xHat ∈ 𝒳(Spec H.hullRing)` together with compatible isomorphisms
  `e n : (H.toArtinSpec n)^* xHat ≅ H.obj n`.
-/

@[expose] public section

open CategoryTheory Limits Opposite IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.Deformation
open TauCeti.Deformation.ArtinLocalAlg
open PaperLib.AlgebraicGeometry.ArtinModuli

attribute [local instance] uliftCategory

/-! ### 1. Pseudofunctor Coherence & Multi-Step Transitions on `SchlessingerHullSeq` -/

section MultiStepTransitions

/-- Contravariance of `artinHomSpec` on compositions in `ArtinLocalAlg.{0, u} ℤ k`. -/
lemma artinHomSpec_comp {k : Type u} [Field k] {A B C : ArtinLocalAlg.{0, u} ℤ k}
    (f : A ⟶ B) (g : B ⟶ C) :
    artinHomSpec (f ≫ g) = artinHomSpec g ≫ artinHomSpec f := by
  rw [artinHomSpec_eq, artinHomSpec_eq, artinHomSpec_eq, ← Spec.map_comp]
  rfl

/-- `artinHomSpec` sends identities in `ArtinLocalAlg.{0, u} ℤ k` to scheme identities. -/
lemma artinHomSpec_id {k : Type u} [Field k] (A : ArtinLocalAlg.{0, u} ℤ k) :
    artinHomSpec (𝟙 A) = 𝟙 (Spec (CommRingCat.of A.obj.left)) := by
  rw [artinHomSpec_eq, ← Spec.map_id]
  rfl

/-- Canonical isomorphism `f^* x ≅ x` when `f : X ⟶ X` equals `𝟙 X`. -/
noncomputable def mapIdIso {𝒳 : SchPseudofunctor.{u}} {X : Scheme.{u}}
    (x : 𝒳.obj (.mk (op X))) {f : X ⟶ X} (hf : f = 𝟙 X) :
    (𝒳.map f.op.toLoc).toFunctor.obj x ≅ x := by
  subst hf
  exact (Cat.Hom.toNatIso (𝒳.mapId (.mk (op X)))).app x

/-- Cancellation of `mcIso` with `mapIdIso` on the left factor. -/
lemma mcIso_mapIdIso_left {𝒳 : SchPseudofunctor.{u}} {X Y : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) {f : X ⟶ X} (hf : f = 𝟙 X) (g : Y ⟶ X) (h : g ≫ f = g) :
    (mcIso M f g g h).hom ≫
        (𝒳.map g.op.toLoc).toFunctor.map (mapIdIso M hf).hom = 𝟙 _ := by
  subst hf
  exact mcIso_id_left M g

/-- Cancellation of `mcIso` with `mapIdIso` on the right factor. -/
lemma mcIso_mapIdIso_right {𝒳 : SchPseudofunctor.{u}} {X Y : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) {g : Y ⟶ Y} (hg : g = 𝟙 Y) (h : g ≫ f = f) :
    (mcIso M f g f h).hom ≫
        (mapIdIso ((𝒳.map f.op.toLoc).toFunctor.obj M) hg).hom = 𝟙 _ := by
  subst hg
  exact mcIso_id_right M f

/-- Naturality of `mapIdIso` with respect to morphisms `φ : M ⟶ N`. -/
lemma mapIdIso_naturality {𝒳 : SchPseudofunctor.{u}} {X : Scheme.{u}}
    {M N : 𝒳.obj (.mk (op X))} (φ : M ⟶ N) {f : X ⟶ X} (hf : f = 𝟙 X) :
    (𝒳.map f.op.toLoc).toFunctor.map φ ≫ (mapIdIso N hf).hom = (mapIdIso M hf).hom ≫ φ := by
  subst hf
  exact (Cat.Hom.toNatIso (𝒳.mapId (.mk (op X)))).hom.naturality φ

/-- Inverse form of `mcIso_pentagon`. -/
lemma mcIso_pentagon_inv {𝒳 : SchPseudofunctor.{u}} {X Y Z W : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z)
    (gf : Z ⟶ X) (hg : W ⟶ Y) (hgf : W ⟶ X)
    (h₁ : g ≫ f = gf) (h₂ : h ≫ g = hg) (h₃ : h ≫ gf = hgf) :
    (𝒳.map h.op.toLoc).toFunctor.map (mcIso M f g gf h₁).inv ≫
        (mcIso M gf h hgf h₃).inv =
      (mcIso ((𝒳.map f.op.toLoc).toFunctor.obj M) g h hg h₂).inv ≫
        (mcIso M f hg hgf (by rw [← h₂, Category.assoc, h₁, h₃])).inv := by
  have hIso : mcIso M gf h hgf h₃ ≪≫
      (𝒳.map h.op.toLoc).toFunctor.mapIso (mcIso M f g gf h₁) =
      mcIso M f hg hgf (by rw [← h₂, Category.assoc, h₁, h₃]) ≪≫
        mcIso ((𝒳.map f.op.toLoc).toFunctor.obj M) g h hg h₂ :=
    Iso.ext (mcIso_pentagon M f g h gf hg hgf h₁ h₂ h₃)
  exact congrArg Iso.inv hIso

variable {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k] [Finite k]
  {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}

/-- Antitonicity `H.I n ≤ H.I m` for `m ≤ n`. -/
lemma SchlessingerHullSeq.I_antitone_le (H : SchlessingerHullSeq 𝒳 x₀) {m n : ℕ} (h : m ≤ n) :
    H.I n ≤ H.I m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (H.I_antitone _).trans ih

/-- Multi-step quotient morphism `H.artin n ⟶ H.artin m` for `m ≤ n`. -/
noncomputable def SchlessingerHullSeq.quotHom (H : SchlessingerHullSeq 𝒳 x₀) {m n : ℕ}
    (h : m ≤ n) : H.artin n ⟶ H.artin m :=
  quotArtinHom H.C.toUnramifiedCohenRing H.d (H.I_antitone_le h)

/-- The multi-step quotient morphism `H.quotHom h` acts on quotient classes by reducing modulo
`H.I m`. -/
@[simp]
lemma SchlessingerHullSeq.quotHom_apply_mk (H : SchlessingerHullSeq 𝒳 x₀) {m n : ℕ} (h : m ≤ n)
    (s : MvPowerSeries (Fin H.d) H.C.ring) :
    (H.quotHom h).hom.left.hom (Ideal.Quotient.mk (H.I n) s) = Ideal.Quotient.mk (H.I m) s :=
  quotArtinHom_apply_mk H.C.toUnramifiedCohenRing H.d (H.I_antitone_le h) s

/-- The reflexive quotient morphism `H.quotHom (le_refl n)` is the identity on `H.artin n`. -/
@[simp]
lemma SchlessingerHullSeq.quotHom_refl (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    H.quotHom (le_refl n) = 𝟙 (H.artin n) :=
  quotArtinHom_refl H.C.toUnramifiedCohenRing H.d

/-- The one-step quotient morphism `H.quotHom (Nat.le_succ n)` equals `H.stepHom n`. -/
@[simp]
lemma SchlessingerHullSeq.quotHom_step (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    H.quotHom (Nat.le_succ n) = H.stepHom n := rfl

/-- Composition compatibility of `H.quotHom` along `l ≤ m ≤ n`. -/
lemma SchlessingerHullSeq.quotHom_comp (H : SchlessingerHullSeq 𝒳 x₀) {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    H.quotHom hmn ≫ H.quotHom hlm = H.quotHom (hlm.trans hmn) :=
  quotArtinHom_comp H.C.toUnramifiedCohenRing H.d (H.I_antitone_le hmn) (H.I_antitone_le hlm)

/-- Auxiliary recursion on `d = n - m` defining the multi-step transition isomorphism. -/
noncomputable def SchlessingerHullSeq.transBetweenAux (H : SchlessingerHullSeq 𝒳 x₀)
    (m : ℕ) : ∀ d : ℕ,
    (𝒳.map (artinHomSpec (H.quotHom (Nat.le_add_right m d))).op.toLoc).toFunctor.obj
      (H.obj (m + d)) ≅ H.obj m
  | 0 => mapIdIso (H.obj m) (by
      change artinHomSpec (H.quotHom (le_refl m)) = 𝟙 _
      rw [H.quotHom_refl, artinHomSpec_id])
  | d + 1 =>
    mcIso (H.obj (m + d + 1)) (artinHomSpec (H.stepHom (m + d)))
      (artinHomSpec (H.quotHom (Nat.le_add_right m d)))
      (artinHomSpec (H.quotHom (Nat.le_add_right m (d + 1))))
      (by rw [← artinHomSpec_comp, ← H.quotHom_step, H.quotHom_comp]) ≪≫
      (𝒳.map (artinHomSpec (H.quotHom (Nat.le_add_right m d))).op.toLoc).toFunctor.mapIso
        (H.trans (m + d)) ≪≫ H.transBetweenAux m d

/-- Equality cast for `transBetweenAux`. -/
noncomputable def SchlessingerHullSeq.transBetweenCast (H : SchlessingerHullSeq 𝒳 x₀)
    {m n₁ n₂ : ℕ} (heq : n₁ = n₂) (h₁ : m ≤ n₁)
    (e : (𝒳.map (artinHomSpec (H.quotHom h₁)).op.toLoc).toFunctor.obj (H.obj n₁) ≅ H.obj m) :
    (𝒳.map (artinHomSpec (H.quotHom (heq ▸ h₁))).op.toLoc).toFunctor.obj (H.obj n₂) ≅ H.obj m := by
  subst heq
  exact e

/-- Multi-step transition isomorphism `(H.quotHom h)^* (H.obj n) ≅ H.obj m` for `m ≤ n`. -/
noncomputable def SchlessingerHullSeq.transBetween (H : SchlessingerHullSeq 𝒳 x₀)
    {m n : ℕ} (h : m ≤ n) :
    (𝒳.map (artinHomSpec (H.quotHom h)).op.toLoc).toFunctor.obj (H.obj n) ≅ H.obj m :=
  H.transBetweenCast (Nat.add_sub_of_le h) (Nat.le_add_right m (n - m))
    (H.transBetweenAux m (n - m))

/-- For `n = m + d`, `H.transBetween (Nat.le_add_right m d)` equals `H.transBetweenAux m d`. -/
lemma SchlessingerHullSeq.transBetween_add (H : SchlessingerHullSeq 𝒳 x₀) (m d : ℕ) :
    H.transBetween (Nat.le_add_right m d) = H.transBetweenAux m d := by
  dsimp only [SchlessingerHullSeq.transBetween]
  suffices ∀ (k : ℕ) (hk : m + k = m + d),
      H.transBetweenCast hk (Nat.le_add_right m k) (H.transBetweenAux m k) =
        H.transBetweenAux m d by
    exact this (m + d - m) (Nat.add_sub_of_le (Nat.le_add_right m d))
  intro k hk
  obtain rfl : k = d := Nat.add_left_cancel hk
  rfl

/-- At `m = n`, `H.transBetween (le_refl m)` reduces to the identity coherence isomorphism
`mapIdIso (H.obj m) _`. -/
lemma SchlessingerHullSeq.transBetween_refl (H : SchlessingerHullSeq 𝒳 x₀) (m : ℕ) :
    H.transBetween (le_refl m) =
      mapIdIso (H.obj m) (by rw [H.quotHom_refl, artinHomSpec_id]) :=
  H.transBetween_add m 0

/-- Inductive step formula expressing `H.transBetween (Nat.le_succ_of_le hmj)` via `mcIso`, the
one-step transition `H.trans j`, and `H.transBetween hmj`. -/
lemma SchlessingerHullSeq.transBetween_succ (H : SchlessingerHullSeq 𝒳 x₀) {m j : ℕ}
    (hmj : m ≤ j) :
    H.transBetween (Nat.le_succ_of_le hmj) =
      mcIso (H.obj (j + 1)) (artinHomSpec (H.stepHom j)) (artinHomSpec (H.quotHom hmj))
        (artinHomSpec (H.quotHom (Nat.le_succ_of_le hmj)))
        (by rw [← artinHomSpec_comp, ← H.quotHom_step, H.quotHom_comp]) ≪≫
        (𝒳.map (artinHomSpec (H.quotHom hmj)).op.toLoc).toFunctor.mapIso (H.trans j) ≪≫
        H.transBetween hmj := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  rw [H.transBetween_add m (d + 1), H.transBetween_add m d]
  rfl

/-- The one-step transition morphism `(H.transBetween (Nat.le_succ n)).hom` agrees with
`(H.trans n).hom`. -/
lemma SchlessingerHullSeq.transBetween_step (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    (H.transBetween (Nat.le_succ n)).hom = (H.trans n).hom := by
  rw [H.transBetween_succ (le_refl n), H.transBetween_refl]
  dsimp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
  rw [mapIdIso_naturality (H.trans n).hom (by rw [H.quotHom_refl, artinHomSpec_id]),
    ← Category.assoc]
  have hid : (mcIso (H.obj (n + 1)) (artinHomSpec (H.stepHom n))
      (artinHomSpec (H.quotHom (le_refl n))) (artinHomSpec (H.quotHom (Nat.le_succ n)))
      (by rw [← artinHomSpec_comp, ← H.quotHom_step, H.quotHom_comp])).hom ≫
      (mapIdIso ((𝒳.map (artinHomSpec (H.stepHom n)).op.toLoc).toFunctor.obj (H.obj (n + 1)))
        (by rw [H.quotHom_refl, artinHomSpec_id])).hom = 𝟙 _ :=
    mcIso_mapIdIso_right (H.obj (n + 1)) (artinHomSpec (H.stepHom n))
      (by rw [H.quotHom_refl, artinHomSpec_id]) _
  rw [hid]
  exact Category.id_comp _

/-- Composition coherence of `H.transBetween` for `l ≤ m ≤ n`. -/
lemma SchlessingerHullSeq.transBetween_comp (H : SchlessingerHullSeq 𝒳 x₀) {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    (mcIso (H.obj n) (artinHomSpec (H.quotHom hmn)) (artinHomSpec (H.quotHom hlm))
      (artinHomSpec (H.quotHom (hlm.trans hmn)))
      (by rw [← artinHomSpec_comp, H.quotHom_comp])).hom ≫
      (𝒳.map (artinHomSpec (H.quotHom hlm)).op.toLoc).toFunctor.map (H.transBetween hmn).hom ≫
      (H.transBetween hlm).hom = (H.transBetween (hlm.trans hmn)).hom := by
  induction hmn with
  | refl =>
    rw [H.transBetween_refl, ← Category.assoc,
      mcIso_mapIdIso_left (H.obj m) (by rw [H.quotHom_refl, artinHomSpec_id])
        (artinHomSpec (H.quotHom hlm)),
      Category.id_comp]
  | @step j hmj ih =>
    change (mcIso (H.obj (j + 1)) (artinHomSpec (H.quotHom (Nat.le_succ_of_le hmj)))
      (artinHomSpec (H.quotHom hlm))
      (artinHomSpec (H.quotHom (Nat.le_succ_of_le (hlm.trans hmj)))) _).hom ≫
      (𝒳.map (artinHomSpec (H.quotHom hlm)).op.toLoc).toFunctor.map
        (H.transBetween (Nat.le_succ_of_le hmj)).hom ≫
      (H.transBetween hlm).hom = (H.transBetween (Nat.le_succ_of_le (hlm.trans hmj))).hom
    rw [H.transBetween_succ (hlm.trans hmj), H.transBetween_succ hmj]
    dsimp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hp := mcIso_pentagon (H.obj (j + 1)) (artinHomSpec (H.stepHom j))
      (artinHomSpec (H.quotHom hmj)) (artinHomSpec (H.quotHom hlm))
      (artinHomSpec (H.quotHom (Nat.le_succ_of_le hmj)))
      (artinHomSpec (H.quotHom (hlm.trans hmj)))
      (artinHomSpec (H.quotHom (Nat.le_succ_of_le (hlm.trans hmj))))
      (by rw [← artinHomSpec_comp, ← H.quotHom_step, H.quotHom_comp])
      (by rw [← artinHomSpec_comp, H.quotHom_comp])
      (by rw [← artinHomSpec_comp, H.quotHom_comp])
    have hnat := mcIso_naturality (H.trans j).hom (artinHomSpec (H.quotHom hmj))
      (artinHomSpec (H.quotHom hlm)) (artinHomSpec (H.quotHom (hlm.trans hmj)))
      (by rw [← artinHomSpec_comp, H.quotHom_comp])
    rw [← Category.assoc (mcIso (H.obj (j + 1)) _ _ _ _).hom, hp, Category.assoc,
      ← Category.assoc (mcIso _ (artinHomSpec (H.quotHom hmj))
        (artinHomSpec (H.quotHom hlm)) (artinHomSpec (H.quotHom (hlm.trans hmj))) _).hom,
      ← hnat, Category.assoc, ih]

/-- Framing compatibility of `H.transBetween h`. -/
lemma SchlessingerHullSeq.transBetween_framing (H : SchlessingerHullSeq 𝒳 x₀) {m n : ℕ}
    (h : m ≤ n) :
    (mcIso (H.obj n) (artinHomSpec (H.quotHom h)) (artinAugSpec (H.artin m))
      (artinAugSpec (H.artin n)) (artinAugSpec_comp_artinHomSpecZ (H.quotHom h))).hom ≫
      (𝒳.map (artinAugSpec (H.artin m)).op.toLoc).toFunctor.map (H.transBetween h).hom ≫
      (H.framing m).hom = (H.framing n).hom := by
  induction h with
  | refl =>
    rw [H.transBetween_refl, ← Category.assoc,
      mcIso_mapIdIso_left (H.obj m) (by rw [H.quotHom_refl, artinHomSpec_id])
        (artinAugSpec (H.artin m)),
      Category.id_comp]
  | @step j hmj ih =>
    change (mcIso (H.obj (j + 1)) (artinHomSpec (H.quotHom (Nat.le_succ_of_le hmj)))
      (artinAugSpec (H.artin m)) (artinAugSpec (H.artin (j + 1))) _).hom ≫
      (𝒳.map (artinAugSpec (H.artin m)).op.toLoc).toFunctor.map
        (H.transBetween (Nat.le_succ_of_le hmj)).hom ≫
      (H.framing m).hom = (H.framing (j + 1)).hom
    rw [H.transBetween_succ hmj]
    dsimp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hp := mcIso_pentagon (H.obj (j + 1)) (artinHomSpec (H.stepHom j))
      (artinHomSpec (H.quotHom hmj)) (artinAugSpec (H.artin m))
      (artinHomSpec (H.quotHom (Nat.le_succ_of_le hmj)))
      (artinAugSpec (H.artin j)) (artinAugSpec (H.artin (j + 1)))
      (by rw [← artinHomSpec_comp, ← H.quotHom_step, H.quotHom_comp])
      (artinAugSpec_comp_artinHomSpecZ (H.quotHom hmj))
      (artinAugSpec_comp_artinHomSpecZ (H.quotHom (Nat.le_succ_of_le hmj)))
    have hnat := mcIso_naturality (H.trans j).hom (artinHomSpec (H.quotHom hmj))
      (artinAugSpec (H.artin m)) (artinAugSpec (H.artin j))
      (artinAugSpec_comp_artinHomSpecZ (H.quotHom hmj))
    rw [← Category.assoc (mcIso (H.obj (j + 1)) _ _ _ _).hom, hp, Category.assoc,
      ← Category.assoc (mcIso _ (artinHomSpec (H.quotHom hmj))
        (artinAugSpec (H.artin m)) (artinAugSpec (H.artin j)) _).hom,
      ← hnat, Category.assoc, ih, H.trans_framing j, Iso.hom_inv_id_assoc]

/-- Pushing `H.deformClass n` forward along `H.quotHom h` recovers `H.deformClass m` for
`m ≤ n`. -/
@[simp]
lemma SchlessingerHullSeq.quotHom_map_deformClass (H : SchlessingerHullSeq 𝒳 x₀) {m n : ℕ}
    (h : m ≤ n) :
    (stackDeformFunctorZ 𝒳 x₀).map (H.quotHom h) (H.deformClass n) = H.deformClass m := by
  apply _root_.Quotient.sound
  refine ⟨H.transBetween h, ?_⟩
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp]
  exact H.transBetween_framing h

end MultiStepTransitions

/-! ### 2. Limit Ring, Chevalley Cofinality, and Effectivization -/

section LimitRingAndEffectivization

variable {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k] [Finite k]
  {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}

/-- The limit ideal `I∞ = ⨅ n, H.I n` in `MvPowerSeries (Fin H.d) H.C.ring`. -/
noncomputable def SchlessingerHullSeq.limitIdeal (H : SchlessingerHullSeq 𝒳 x₀) :
    Ideal (MvPowerSeries (Fin H.d) H.C.ring) :=
  ⨅ n : ℕ, H.I n

/-- The limit ideal `H.limitIdeal` is contained in `H.I n` for every `n : ℕ`. -/
lemma SchlessingerHullSeq.limitIdeal_le (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    H.limitIdeal ≤ H.I n :=
  iInf_le H.I n

/-- The limit ideal `H.limitIdeal` lies inside the maximal ideal of
`MvPowerSeries (Fin H.d) H.C.ring`. -/
lemma SchlessingerHullSeq.limitIdeal_le_max (H : SchlessingerHullSeq 𝒳 x₀) :
    H.limitIdeal ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin H.d) H.C.ring) :=
  (H.limitIdeal_le 0).trans (H.I_le_max 0)

/-- The complete Noetherian local hull ring
`R = MvPowerSeries (Fin H.d) H.C.ring ⧸ H.limitIdeal`. -/
abbrev SchlessingerHullSeq.hullRing (H : SchlessingerHullSeq 𝒳 x₀) : Type u :=
  MvPowerSeries (Fin H.d) H.C.ring ⧸ H.limitIdeal

/-- The limit hull ring `H.hullRing` is a local ring. -/
lemma SchlessingerHullSeq.isLocalRing_hullRing (H : SchlessingerHullSeq 𝒳 x₀) :
    IsLocalRing H.hullRing :=
  isLocalRing_quotient_of_le_maximalIdeal H.limitIdeal_le_max

/-- The limit hull ring `H.hullRing` is adically complete with respect to its maximal ideal. -/
lemma SchlessingerHullSeq.isAdicComplete_hullRing (H : SchlessingerHullSeq 𝒳 x₀) :
    let _ : IsLocalRing H.hullRing := H.isLocalRing_hullRing
    IsAdicComplete (IsLocalRing.maximalIdeal H.hullRing) H.hullRing := by
  let _ : IsLocalRing H.hullRing := H.isLocalRing_hullRing
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin H.d) H.C.ring))
      (MvPowerSeries (Fin H.d) H.C.ring) :=
    isAdicComplete_mvPowerSeries_maximalIdeal H.d
  have hne : H.limitIdeal ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top H.limitIdeal_le_max
  exact isAdicComplete_quotient_maximalIdeal H.limitIdeal hne

/-- The maximal ideal of `H.hullRing` is the image of the maximal ideal of
`MvPowerSeries (Fin H.d) H.C.ring` under the quotient homomorphism. -/
lemma SchlessingerHullSeq.maximalIdeal_hullRing (H : SchlessingerHullSeq 𝒳 x₀) :
    let _ : IsLocalRing H.hullRing := H.isLocalRing_hullRing
    IsLocalRing.maximalIdeal H.hullRing =
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin H.d) H.C.ring)).map
        (Ideal.Quotient.mk H.limitIdeal) := by
  let _ : IsLocalRing H.hullRing := H.isLocalRing_hullRing
  exact (IsLocalRing.eq_maximalIdeal
    (isMaximal_map_maximalIdeal_quotient H.limitIdeal_le_max)).symm

/-- Canonical residue augmentation `H.hullRing →+* k`. -/
noncomputable def SchlessingerHullSeq.hullAug (H : SchlessingerHullSeq 𝒳 x₀) :
    H.hullRing →+* k :=
  Ideal.Quotient.lift H.limitIdeal (cohenPowAug H.C.toUnramifiedCohenRing H.d) fun x hx ↦ by
    rw [← RingHom.mem_ker, ker_cohenPowAug]
    exact H.limitIdeal_le_max hx

/-- Evaluating `H.hullAug` on a quotient class modulo `H.limitIdeal` agrees with
`cohenPowAug H.C.toUnramifiedCohenRing H.d`. -/
@[simp]
lemma SchlessingerHullSeq.hullAug_mk (H : SchlessingerHullSeq 𝒳 x₀)
    (s : MvPowerSeries (Fin H.d) H.C.ring) :
    H.hullAug (Ideal.Quotient.mk H.limitIdeal s) =
      cohenPowAug H.C.toUnramifiedCohenRing H.d s := rfl

/-- The canonical residue augmentation `H.hullAug : H.hullRing →+* k` is surjective. -/
lemma SchlessingerHullSeq.hullAug_surjective (H : SchlessingerHullSeq 𝒳 x₀) :
    Function.Surjective H.hullAug := fun c ↦ by
  obtain ⟨s, hs⟩ := cohenPowAug_surjective H.C.toUnramifiedCohenRing H.d c
  exact ⟨Ideal.Quotient.mk H.limitIdeal s, hs⟩

/-- The kernel of the residue augmentation `H.hullAug` equals the maximal ideal of
`H.hullRing`. -/
lemma SchlessingerHullSeq.ker_hullAug (H : SchlessingerHullSeq 𝒳 x₀) :
    let _ : IsLocalRing H.hullRing := H.isLocalRing_hullRing
    RingHom.ker H.hullAug = IsLocalRing.maximalIdeal H.hullRing := by
  let _ : IsLocalRing H.hullRing := H.isLocalRing_hullRing
  dsimp only
  rw [H.maximalIdeal_hullRing]
  ext x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, H.hullAug_mk, ← RingHom.mem_ker, ker_cohenPowAug,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro hs; exact ⟨s, hs, rfl⟩
  · rintro ⟨t, ht, hts⟩
    have hdiff : s - t ∈ H.limitIdeal := Ideal.Quotient.eq.mp hts.symm
    have hrew : s = t + (s - t) := (add_sub_cancel t s).symm
    rw [hrew]; exact add_mem ht (H.limitIdeal_le_max hdiff)

/-- Closed point morphism `Spec k ⟶ Spec H.hullRing` induced by `H.hullAug`. -/
noncomputable def SchlessingerHullSeq.hullAugSpec (H : SchlessingerHullSeq 𝒳 x₀) :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of H.hullRing) :=
  Spec.map (CommRingCat.ofHom H.hullAug)

/-- Canonical quotient ring homomorphism `H.hullRing →+* (H.artin n).obj.left`. -/
noncomputable def SchlessingerHullSeq.toArtin (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    H.hullRing →+* (H.artin n).obj.left :=
  Ideal.Quotient.factor (H.limitIdeal_le n)

/-- The canonical quotient homomorphism `H.toArtin n` maps a class modulo `H.limitIdeal` to its
class modulo `H.I n`. -/
@[simp]
lemma SchlessingerHullSeq.toArtin_mk (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ)
    (s : MvPowerSeries (Fin H.d) H.C.ring) :
    H.toArtin n (Ideal.Quotient.mk H.limitIdeal s) = Ideal.Quotient.mk (H.I n) s := rfl

/-- Compatibility of the quotient ring homomorphisms `H.toArtin` with `H.quotHom h` for
`m ≤ n`. -/
lemma SchlessingerHullSeq.toArtin_comp_quotHom (H : SchlessingerHullSeq 𝒳 x₀) {m n : ℕ}
    (h : m ≤ n) :
    (H.quotHom h).hom.left.hom.toRingHom.comp (H.toArtin n) = H.toArtin m := by
  ext s
  exact H.quotHom_apply_mk h s

/-- Compatibility of `H.toArtin n` with the residue augmentations of `H.artin n` and
`H.hullRing`. -/
lemma SchlessingerHullSeq.aug_comp_toArtin (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    (H.artin n).augmentation.toRingHom.comp (H.toArtin n) = H.hullAug := by
  ext s
  exact quotArtin_augmentation_mk H.C.toUnramifiedCohenRing H.d (H.I n) (H.I_le_max n)
    ⟨n + 2, H.pow_le n⟩ s

/-- Closed immersion `Spec (H.artin n) ⟶ Spec H.hullRing`. -/
noncomputable def SchlessingerHullSeq.toArtinSpec (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    Spec (CommRingCat.of (H.artin n).obj.left) ⟶ Spec (CommRingCat.of H.hullRing) :=
  Spec.map (CommRingCat.ofHom (H.toArtin n))

/-- Definitional identity `H.toArtinSpec n = Spec.map (CommRingCat.ofHom (H.toArtin n))`. -/
lemma SchlessingerHullSeq.toArtinSpec_eq (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    H.toArtinSpec n = Spec.map (CommRingCat.ofHom (H.toArtin n)) := rfl

/-- Compatibility of the closed immersions `artinHomSpec (H.quotHom h)` and `H.toArtinSpec` for
`m ≤ n`. -/
lemma SchlessingerHullSeq.artinHomSpec_quotHom_comp_toArtinSpec (H : SchlessingerHullSeq 𝒳 x₀)
    {m n : ℕ} (h : m ≤ n) :
    artinHomSpec (H.quotHom h) ≫ H.toArtinSpec n = H.toArtinSpec m := by
  rw [artinHomSpec_eq, SchlessingerHullSeq.toArtinSpec, SchlessingerHullSeq.toArtinSpec,
    ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (H.toArtin_comp_quotHom h)

/-- Compatibility of the closed-point morphisms `artinAugSpec (H.artin n)` and `H.hullAugSpec`
along `H.toArtinSpec n`. -/
lemma SchlessingerHullSeq.artinAugSpec_comp_toArtinSpec (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    artinAugSpec (H.artin n) ≫ H.toArtinSpec n = H.hullAugSpec := by
  rw [artinAugSpec_eq, SchlessingerHullSeq.toArtinSpec, SchlessingerHullSeq.hullAugSpec,
    ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (H.aug_comp_toArtin n)

/-- Chevalley cofinality for `H.I`: for every `m : ℕ`, there exists `N : ℕ` with
`H.I N ≤ H.limitIdeal ⊔ maximalIdeal S ^ m`. -/
lemma SchlessingerHullSeq.exists_chevalley_le (H : SchlessingerHullSeq 𝒳 x₀) (m : ℕ) :
    ∃ N : ℕ, H.I N ≤
      H.limitIdeal ⊔ IsLocalRing.maximalIdeal (MvPowerSeries (Fin H.d) H.C.ring) ^ m := by
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin H.d) H.C.ring))
      (MvPowerSeries (Fin H.d) H.C.ring) :=
    isAdicComplete_mvPowerSeries_maximalIdeal H.d
  exact chevalley_lemma H.I (fun _ _ h ↦ H.I_antitone_le h) m

end LimitRingAndEffectivization

/-- Effectivization of a `SchlessingerHullSeq`: given `HasEffectiveFormalDeformations 𝒳`, there
exists an object `xHat ∈ 𝒳(Spec H.hullRing)` together with compatible isomorphisms
`e n : (H.toArtinSpec n)^* xHat ≅ H.obj n`. -/
theorem exists_effective_hullObj (𝒳 : SchPseudofunctor.{u}) [HasEffectiveFormalDeformations 𝒳]
    {k : Type u} [Field k] [Finite k]
    {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (H : SchlessingerHullSeq 𝒳 x₀) :
    ∃ (xHat : 𝒳.obj (.mk (op (Spec (CommRingCat.of H.hullRing)))))
      (e : ∀ n : ℕ, (𝒳.map (H.toArtinSpec n).op.toLoc).toFunctor.obj xHat ≅ H.obj n),
      ∀ n : ℕ,
        (mcIso xHat (H.toArtinSpec (n + 1)) (artinHomSpec (H.stepHom n)) (H.toArtinSpec n)
          (H.artinHomSpec_quotHom_comp_toArtinSpec (Nat.le_succ n))).hom ≫
          (𝒳.map (artinHomSpec (H.stepHom n)).op.toLoc).toFunctor.map (e (n + 1)).hom ≫
          (H.trans n).hom = (e n).hom := by
  classical
  let S := MvPowerSeries (Fin H.d) H.C.ring
  let 𝔪S : Ideal S := IsLocalRing.maximalIdeal S
  let _ : IsLocalRing H.hullRing := H.isLocalRing_hullRing
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal H.hullRing) H.hullRing :=
    H.isAdicComplete_hullRing
  let 𝔪R : Ideal H.hullRing := IsLocalRing.maximalIdeal H.hullRing
  have hchev : ∀ n : ℕ, ∃ m : ℕ, H.I m ≤ H.limitIdeal ⊔ 𝔪S ^ (n + 1) :=
    fun n ↦ H.exists_chevalley_le (n + 1)
  choose chevIdx hchevIdx using hchev
  let kIdx : ℕ → ℕ :=
    Nat.rec (chevIdx 0) (fun n prev ↦ max (max prev (n + 1)) (chevIdx (n + 1)))
  have hk_mono : ∀ n : ℕ, kIdx n ≤ kIdx (n + 1) := fun n ↦
    (le_max_left (kIdx n) (n + 1)).trans (le_max_left _ _)
  have hk_ge : ∀ n : ℕ, n ≤ kIdx (n + 1) := fun n ↦
    (Nat.le_succ n).trans ((le_max_right (kIdx n) (n + 1)).trans (le_max_left _ _))
  have hk_le_sup : ∀ n : ℕ, H.I (kIdx n) ≤ H.limitIdeal ⊔ 𝔪S ^ (n + 1) := fun n ↦ by
    cases n with
    | zero => exact hchevIdx 0
    | succ n =>
      exact (H.I_antitone_le (le_max_right _ _)).trans (hchevIdx (n + 1))
  have hpow_map : ∀ n : ℕ,
      𝔪R ^ (n + 1) = (𝔪S ^ (n + 1)).map (Ideal.Quotient.mk H.limitIdeal) := by
    intro n
    rw [show 𝔪R = 𝔪S.map (Ideal.Quotient.mk H.limitIdeal) from H.maximalIdeal_hullRing,
      ← Ideal.map_pow]
  have hcomp_kill : ∀ n : ℕ, ∀ s ∈ H.I (kIdx n),
      Ideal.Quotient.mk (𝔪R ^ (n + 1)) (Ideal.Quotient.mk H.limitIdeal s) = 0 := fun n s hs ↦ by
    have hs' := hk_le_sup n hs
    rw [Submodule.mem_sup] at hs'
    obtain ⟨a, ha, b, hb, rfl⟩ := hs'
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, Ideal.Quotient.eq_zero_iff_mem,
      hpow_map n]
    exact Ideal.mem_map_of_mem _ hb
  let φ (n : ℕ) : (H.artin (kIdx n)).obj.left →+* (H.hullRing ⧸ 𝔪R ^ (n + 1)) :=
    Ideal.Quotient.lift (H.I (kIdx n))
      ((Ideal.Quotient.mk (𝔪R ^ (n + 1))).comp (Ideal.Quotient.mk H.limitIdeal))
      (hcomp_kill n)
  let T := AdicThickeningSystem.spf 𝔪R
  let τ (n : ℕ) : T.X n ⟶ Spec (CommRingCat.of (H.artin (kIdx n)).obj.left) :=
    Spec.map (CommRingCat.ofHom (φ n))
  have hτ_comm : ∀ n : ℕ,
      T.ι n ≫ τ (n + 1) = τ n ≫ artinHomSpec (H.quotHom (hk_mono n)) := fun n ↦ by
    rw [artinHomSpec_eq]
    change Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))) ≫
        Spec.map (CommRingCat.ofHom (φ (n + 1))) =
      Spec.map (CommRingCat.ofHom (φ n)) ≫
        Spec.map (CommRingCat.ofHom (H.quotHom (hk_mono n)).hom.left.hom.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := H.I (kIdx (n + 1))) x
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
        (φ (n + 1) (Ideal.Quotient.mk (H.I (kIdx (n + 1))) s)) =
      φ n ((H.quotHom (hk_mono n)).hom.left.hom (Ideal.Quotient.mk (H.I (kIdx (n + 1))) s))
    rw [H.quotHom_apply_mk]
    rfl
  let x' (n : ℕ) : 𝒳.obj (.mk (op (T.X n))) :=
    (𝒳.map (τ n).op.toLoc).toFunctor.obj (H.obj (kIdx n))
  let α' (n : ℕ) : (𝒳.map (T.ι n).op.toLoc).toFunctor.obj (x' (n + 1)) ≅ x' n :=
    (mcIso (H.obj (kIdx (n + 1))) (τ (n + 1)) (T.ι n)
      (τ n ≫ artinHomSpec (H.quotHom (hk_mono n))) (hτ_comm n)).symm ≪≫
      mcIso (H.obj (kIdx (n + 1))) (artinHomSpec (H.quotHom (hk_mono n))) (τ n)
        (τ n ≫ artinHomSpec (H.quotHom (hk_mono n))) rfl ≪≫
      (𝒳.map (τ n).op.toLoc).toFunctor.mapIso (H.transBetween (hk_mono n))
  obtain ⟨xHat, eSpf, heSpf⟩ := HasEffectiveFormalDeformations.effective H.hullRing x' α'
  let ρn (n : ℕ) : T.X n ⟶ Spec (CommRingCat.of H.hullRing) :=
    (AdicThickeningSystem.spfToSpec 𝔪R).app n
  have hpow_kill : ∀ n : ℕ, ∀ r ∈ 𝔪R ^ (n + 1 + 1), H.toArtin n r = 0 := fun n r hr ↦ by
    rw [hpow_map (n + 1), Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    rw [H.toArtin_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (H.pow_le n hs)
  let ψRing (n : ℕ) : (H.hullRing ⧸ 𝔪R ^ (n + 1 + 1)) →+* (H.artin n).obj.left :=
    Ideal.Quotient.lift (𝔪R ^ (n + 1 + 1)) (H.toArtin n) (hpow_kill n)
  let ψ (n : ℕ) : Spec (CommRingCat.of (H.artin n).obj.left) ⟶ T.X (n + 1) :=
    Spec.map (CommRingCat.ofHom (ψRing n))
  have hψ_ρ : ∀ n : ℕ, ψ n ≫ ρn (n + 1) = H.toArtinSpec n := fun n ↦ by
    dsimp only [ρn]
    rw [AdicThickeningSystem.spfToSpec_app]
    change Spec.map (CommRingCat.ofHom (ψRing n)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (𝔪R ^ (n + 1 + 1)))) =
      Spec.map (CommRingCat.ofHom (H.toArtin n))
    rw [← Spec.map_comp]
    congr 1
  have hψ_τ : ∀ n : ℕ, ψ n ≫ τ (n + 1) = artinHomSpec (H.quotHom (hk_ge n)) := fun n ↦ by
    rw [artinHomSpec_eq]
    change Spec.map (CommRingCat.ofHom (ψRing n)) ≫ Spec.map (CommRingCat.ofHom (φ (n + 1))) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := H.I (kIdx (n + 1))) x
    change ψRing n (φ (n + 1) (Ideal.Quotient.mk (H.I (kIdx (n + 1))) s)) =
      (H.quotHom (hk_ge n)).hom.left.hom (Ideal.Quotient.mk (H.I (kIdx (n + 1))) s)
    rw [H.quotHom_apply_mk]
    rfl
  have hψ_ι : ∀ n : ℕ, artinHomSpec (H.stepHom n) ≫ ψ (n + 1) = ψ n ≫ T.ι (n + 1) := fun n ↦ by
    rw [artinHomSpec_eq]
    change Spec.map (CommRingCat.ofHom (H.stepHom n).hom.left.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (ψRing (n + 1))) =
      Spec.map (CommRingCat.ofHom (ψRing n)) ≫
        Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1 + 1)))))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext s
    change (H.stepHom n).hom.left.hom (H.toArtin (n + 1) (Ideal.Quotient.mk H.limitIdeal s)) =
      H.toArtin n (Ideal.Quotient.mk H.limitIdeal s)
    rw [H.toArtin_mk, H.stepHom_apply_mk, H.toArtin_mk]
  let e (n : ℕ) : (𝒳.map (H.toArtinSpec n).op.toLoc).toFunctor.obj xHat ≅ H.obj n :=
    mcIso xHat (ρn (n + 1)) (ψ n) (H.toArtinSpec n) (hψ_ρ n) ≪≫
      (𝒳.map (ψ n).op.toLoc).toFunctor.mapIso (eSpf (n + 1)) ≪≫
      (mcIso (H.obj (kIdx (n + 1))) (τ (n + 1)) (ψ n)
        (artinHomSpec (H.quotHom (hk_ge n))) (hψ_τ n)).symm ≪≫
      H.transBetween (hk_ge n)
  refine ⟨xHat, e, fun n ↦ ?_⟩
  let q_step := artinHomSpec (H.stepHom n)
  let q_ge1 := artinHomSpec (H.quotHom (hk_ge (n + 1)))
  let q_ge0 := artinHomSpec (H.quotHom (hk_ge n))
  let q_mono := artinHomSpec (H.quotHom (hk_mono (n + 1)))
  let q_all := artinHomSpec (H.quotHom ((hk_ge n).trans (hk_mono (n + 1))))
  have h_mid : q_step ≫ q_ge1 = q_all := by
    rw [← artinHomSpec_comp, ← H.quotHom_step, H.quotHom_comp]
  have h_mid2 : q_ge0 ≫ q_mono = q_all := by
    rw [← artinHomSpec_comp, H.quotHom_comp]
  have hρ_nat : T.ι (n + 1) ≫ ρn (n + 2) = ρn (n + 1) :=
    ((AdicThickeningSystem.spfToSpec 𝔪R).naturality (n + 1)).trans (Category.comp_id _)
  have heSpf_n : (mcIso xHat (ρn (n + 2)) (T.ι (n + 1)) (ρn (n + 1)) hρ_nat).hom ≫
      (𝒳.map (T.ι (n + 1)).op.toLoc).toFunctor.map (eSpf (n + 2)).hom ≫
      (α' (n + 1)).hom = (eSpf (n + 1)).hom := heSpf (n + 1)
  have hstep_obj : (mcIso (H.obj (kIdx (n + 2))) q_ge1 q_step q_all h_mid).hom ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map (H.transBetween (hk_ge (n + 1))).hom ≫
      (H.trans n).hom =
      (mcIso (H.obj (kIdx (n + 2))) q_mono q_ge0 q_all h_mid2).hom ≫
      (𝒳.map q_ge0.op.toLoc).toFunctor.map (H.transBetween (hk_mono (n + 1))).hom ≫
      (H.transBetween (hk_ge n)).hom := by
    have h1 := H.transBetween_comp (Nat.le_succ n) (hk_ge (n + 1))
    have h2 := H.transBetween_comp (hk_ge n) (hk_mono (n + 1))
    rw [H.transBetween_step n] at h1
    exact h1.trans h2.symm
  dsimp only [e, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  let μ := ψ n ≫ T.ι (n + 1)
  have hμ_τ : μ ≫ τ (n + 2) = q_all := by
    dsimp only [μ]; rw [Category.assoc, hτ_comm (n + 1), ← Category.assoc, hψ_τ n, h_mid2]
  have h1 : (mcIso xHat (H.toArtinSpec (n + 1)) q_step (H.toArtinSpec n)
        (H.artinHomSpec_quotHom_comp_toArtinSpec (Nat.le_succ n))).hom ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map
        (mcIso xHat (ρn (n + 2)) (ψ (n + 1)) (H.toArtinSpec (n + 1)) (hψ_ρ (n + 1))).hom ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map
        ((𝒳.map (ψ (n + 1)).op.toLoc).toFunctor.map (eSpf (n + 2)).hom) =
      (mcIso xHat (ρn (n + 1)) (ψ n) (H.toArtinSpec n) (hψ_ρ n)).hom ≫
      (𝒳.map (ψ n).op.toLoc).toFunctor.map
        ((mcIso xHat (ρn (n + 2)) (T.ι (n + 1)) (ρn (n + 1)) hρ_nat).hom ≫
          (𝒳.map (T.ι (n + 1)).op.toLoc).toFunctor.map (eSpf (n + 2)).hom) ≫
      (mcIso (x' (n + 2)) (T.ι (n + 1)) (ψ n) μ rfl).inv ≫
      (mcIso (x' (n + 2)) (ψ (n + 1)) q_step μ (hψ_ι n)).hom := by
    have hp1 := mcIso_pentagon xHat (ρn (n + 2)) (ψ (n + 1)) q_step (H.toArtinSpec (n + 1)) μ
      (H.toArtinSpec n) (hψ_ρ (n + 1)) (hψ_ι n)
      (H.artinHomSpec_quotHom_comp_toArtinSpec (Nat.le_succ n))
    have hnat1 := mcIso_naturality (eSpf (n + 2)).hom (ψ (n + 1)) q_step μ (hψ_ι n)
    have hp2 := mcIso_pentagon xHat (ρn (n + 2)) (T.ι (n + 1)) (ψ n) (ρn (n + 1)) μ
      (H.toArtinSpec n) hρ_nat rfl (hψ_ρ n)
    have hnat2 := mcIso_naturality (eSpf (n + 2)).hom (T.ι (n + 1)) (ψ n) μ rfl
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc (mcIso xHat (H.toArtinSpec (n + 1)) q_step (H.toArtinSpec n)
        (H.artinHomSpec_quotHom_comp_toArtinSpec (Nat.le_succ n))).hom,
      hp1, Category.assoc, ← hnat1,
      ← Category.assoc (mcIso xHat (ρn (n + 1)) (ψ n) (H.toArtinSpec n) (hψ_ρ n)).hom,
      hp2, Category.assoc, ← Category.assoc (mcIso _ (T.ι (n + 1)) (ψ n) μ rfl).hom,
      ← hnat2, Category.assoc, Iso.hom_inv_id_assoc]
  have h2 : (mcIso (x' (n + 2)) (ψ (n + 1)) q_step μ (hψ_ι n)).hom ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map
        (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) (ψ (n + 1)) q_ge1 (hψ_τ (n + 1))).inv ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map (H.transBetween (hk_ge (n + 1))).hom ≫
      (H.trans n).hom =
      (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) μ q_all hμ_τ).inv ≫
      (mcIso (H.obj (kIdx (n + 2))) q_mono q_ge0 q_all h_mid2).hom ≫
      (𝒳.map q_ge0.op.toLoc).toFunctor.map (H.transBetween (hk_mono (n + 1))).hom ≫
      (H.transBetween (hk_ge n)).hom := by
    have hp := mcIso_pentagon (H.obj (kIdx (n + 2))) (τ (n + 2)) (ψ (n + 1)) q_step q_ge1 μ q_all
      (hψ_τ (n + 1)) (hψ_ι n) h_mid
    have hstep_mc :
        (mcIso (x' (n + 2)) (ψ (n + 1)) q_step μ (hψ_ι n)).hom ≫
          (𝒳.map q_step.op.toLoc).toFunctor.map
            (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) (ψ (n + 1)) q_ge1 (hψ_τ (n + 1))).inv =
        (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) μ q_all hμ_τ).inv ≫
          (mcIso (H.obj (kIdx (n + 2))) q_ge1 q_step q_all h_mid).hom := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hp, Category.assoc,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, hstep_mc, Category.assoc, Category.assoc, hstep_obj]
  have h3 : (mcIso (x' (n + 2)) (T.ι (n + 1)) (ψ n) μ rfl).inv ≫
      (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) μ q_all hμ_τ).inv ≫
      (mcIso (H.obj (kIdx (n + 2))) q_mono q_ge0 q_all h_mid2).hom ≫
      (𝒳.map q_ge0.op.toLoc).toFunctor.map (H.transBetween (hk_mono (n + 1))).hom =
      (𝒳.map (ψ n).op.toLoc).toFunctor.map (α' (n + 1)).hom ≫
      (mcIso (H.obj (kIdx (n + 1))) (τ (n + 1)) (ψ n) q_ge0 (hψ_τ n)).inv := by
    dsimp only [α', Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hpL := mcIso_pentagon_inv (H.obj (kIdx (n + 2))) (τ (n + 2)) (T.ι (n + 1)) (ψ n)
      (τ (n + 1) ≫ q_mono) μ q_all (hτ_comm (n + 1)) rfl
      (by rw [← Category.assoc, hψ_τ n, h_mid2])
    have hpR := mcIso_pentagon (H.obj (kIdx (n + 2))) q_mono (τ (n + 1)) (ψ n)
      (τ (n + 1) ≫ q_mono) q_ge0 q_all rfl (hψ_τ n)
      (by rw [← Category.assoc, hψ_τ n, h_mid2])
    have hnatM := mcIso_inv_naturality (H.transBetween (hk_mono (n + 1))).hom
      (τ (n + 1)) (ψ n) q_ge0 (hψ_τ n)
    have hR : (mcIso (H.obj (kIdx (n + 2))) (τ (n + 1) ≫ q_mono) (ψ n) q_all
          (by rw [← Category.assoc, hψ_τ n, h_mid2])).inv ≫
        (mcIso (H.obj (kIdx (n + 2))) q_mono q_ge0 q_all h_mid2).hom =
        (𝒳.map (ψ n).op.toLoc).toFunctor.map
          (mcIso (H.obj (kIdx (n + 2))) q_mono (τ (n + 1))
            (τ (n + 1) ≫ q_mono) rfl).hom ≫
        (mcIso ((𝒳.map q_mono.op.toLoc).toFunctor.obj (H.obj (kIdx (n + 2))))
          (τ (n + 1)) (ψ n) q_ge0 (hψ_τ n)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hpR, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← hpL, Category.assoc, ← Category.assoc (mcIso _ _ _ _ _).inv, hR,
      Category.assoc, ← hnatM]
  calc
    (mcIso xHat (H.toArtinSpec (n + 1)) q_step (H.toArtinSpec n)
        (H.artinHomSpec_quotHom_comp_toArtinSpec (Nat.le_succ n))).hom ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map
        (mcIso xHat (ρn (n + 2)) (ψ (n + 1)) (H.toArtinSpec (n + 1)) (hψ_ρ (n + 1))).hom ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map
        ((𝒳.map (ψ (n + 1)).op.toLoc).toFunctor.map (eSpf (n + 2)).hom) ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map
        (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) (ψ (n + 1)) q_ge1 (hψ_τ (n + 1))).inv ≫
      (𝒳.map q_step.op.toLoc).toFunctor.map (H.transBetween (hk_ge (n + 1))).hom ≫
      (H.trans n).hom
      = ((mcIso xHat (H.toArtinSpec (n + 1)) q_step (H.toArtinSpec n)
            (H.artinHomSpec_quotHom_comp_toArtinSpec (Nat.le_succ n))).hom ≫
          (𝒳.map q_step.op.toLoc).toFunctor.map
            (mcIso xHat (ρn (n + 2)) (ψ (n + 1)) (H.toArtinSpec (n + 1)) (hψ_ρ (n + 1))).hom ≫
          (𝒳.map q_step.op.toLoc).toFunctor.map
            ((𝒳.map (ψ (n + 1)).op.toLoc).toFunctor.map (eSpf (n + 2)).hom)) ≫
        (𝒳.map q_step.op.toLoc).toFunctor.map
          (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) (ψ (n + 1)) q_ge1 (hψ_τ (n + 1))).inv ≫
        (𝒳.map q_step.op.toLoc).toFunctor.map (H.transBetween (hk_ge (n + 1))).hom ≫
        (H.trans n).hom := by simp only [Category.assoc]
    _ = (mcIso xHat (ρn (n + 1)) (ψ n) (H.toArtinSpec n) (hψ_ρ n)).hom ≫
        (𝒳.map (ψ n).op.toLoc).toFunctor.map
          ((mcIso xHat (ρn (n + 2)) (T.ι (n + 1)) (ρn (n + 1)) hρ_nat).hom ≫
            (𝒳.map (T.ι (n + 1)).op.toLoc).toFunctor.map (eSpf (n + 2)).hom) ≫
        (mcIso (x' (n + 2)) (T.ι (n + 1)) (ψ n) μ rfl).inv ≫
        ((mcIso (x' (n + 2)) (ψ (n + 1)) q_step μ (hψ_ι n)).hom ≫
          (𝒳.map q_step.op.toLoc).toFunctor.map
            (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) (ψ (n + 1)) q_ge1 (hψ_τ (n + 1))).inv ≫
          (𝒳.map q_step.op.toLoc).toFunctor.map (H.transBetween (hk_ge (n + 1))).hom ≫
          (H.trans n).hom) := by rw [h1]; simp only [Category.assoc]
    _ = (mcIso xHat (ρn (n + 1)) (ψ n) (H.toArtinSpec n) (hψ_ρ n)).hom ≫
        (𝒳.map (ψ n).op.toLoc).toFunctor.map
          ((mcIso xHat (ρn (n + 2)) (T.ι (n + 1)) (ρn (n + 1)) hρ_nat).hom ≫
            (𝒳.map (T.ι (n + 1)).op.toLoc).toFunctor.map (eSpf (n + 2)).hom) ≫
        ((mcIso (x' (n + 2)) (T.ι (n + 1)) (ψ n) μ rfl).inv ≫
          (mcIso (H.obj (kIdx (n + 2))) (τ (n + 2)) μ q_all hμ_τ).inv ≫
          (mcIso (H.obj (kIdx (n + 2))) q_mono q_ge0 q_all h_mid2).hom ≫
          (𝒳.map q_ge0.op.toLoc).toFunctor.map (H.transBetween (hk_mono (n + 1))).hom) ≫
        (H.transBetween (hk_ge n)).hom := by rw [h2]; simp only [Category.assoc]
    _ = (mcIso xHat (ρn (n + 1)) (ψ n) (H.toArtinSpec n) (hψ_ρ n)).hom ≫
        (𝒳.map (ψ n).op.toLoc).toFunctor.map
          ((mcIso xHat (ρn (n + 2)) (T.ι (n + 1)) (ρn (n + 1)) hρ_nat).hom ≫
            (𝒳.map (T.ι (n + 1)).op.toLoc).toFunctor.map (eSpf (n + 2)).hom ≫
            (α' (n + 1)).hom) ≫
        (mcIso (H.obj (kIdx (n + 1))) (τ (n + 1)) (ψ n) q_ge0 (hψ_τ n)).inv ≫
        (H.transBetween (hk_ge n)).hom := by
          rw [h3]
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = _ := by rw [heSpf_n]

end TauCeti.AlgebraicGeometry
