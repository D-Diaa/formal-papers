module

public import PaperLib.ModelTheory.AbstractElementary.Universality

import PaperLib.ModelTheory.AbstractElementary.ShelahPresentationHanf.ShelahPresentation
import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Galois Saturation, Model Homogeneity, and Categoricity Uniqueness for AECs

This module develops Galois types, Galois saturation, model homogeneity, and universality for
Abstract Elementary Classes (`PaperLib.FirstOrder.Language.StructureClass.IsAEC`):
1. **Amalgamation, JEP, and Galois Types**: `HasAmalgamation`, `HasJointEmbedding`,
   `GaloisTriple`, and `GaloisTypeEqv` (reflexive, symmetric, transitive under AP, relabeling).
2. **Saturation, Homogeneity, Universality**: `IsGaloisSaturated`, `IsModelHomogeneous`, and
   `IsUniversalModel`, with monotonicity, strong-substructure forms, and `HasUniversalPair`.
3. **Equivalence**: `IsModelHomogeneous.isGaloisSaturated`, `IsGaloisSaturated.isModelHomogeneous`,
   and `isGaloisSaturated_iff_isModelHomogeneous` for all $\kappa > \mathrm{ls}$ (regular or
   singular) under AP.
4. **Universality and Uniqueness**: `IsModelHomogeneous.universal_of_card_le`,
   `aecModelHomogeneous_uniqueness`, and `aecGaloisSaturated_uniqueness_modelHomog`.
5. **Non-Vacuity and Sharpness Witnesses** over `Language.empty` and `Theory.propFlagLanguage`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Cardinal CategoryTheory FirstOrder Order Set

namespace ModelTheory.AECHanfRadoSelection

open FirstOrder.Language PaperLib.FirstOrder.Language PaperLib.FirstOrder.Language.StructureClass

universe u v w w'

/-! ### 1. Amalgamation, Joint Embedding, Galois Triples, and Galois Types -/

section GaloisTypes

variable {L : Language.{u, v}}

/-- An abstract structure class $\mathfrak{k}$ has the amalgamation property (AP) when any two
$\mathfrak{k}$-strong embeddings out of $M \in K_{\mathfrak{k}}$ extend into
$P \in K_{\mathfrak{k}}$. -/
def HasAmalgamation (𝔨 : StructureClass.{u, v, w} L) : Prop :=
  ∀ {M N₁ N₂ : Type w} [L.Structure M] [L.Structure N₁] [L.Structure N₂], 𝔨.Mem M →
    𝔨.Mem N₁ → 𝔨.Mem N₂ → ∀ {f₁ : M ↪[L] N₁} {f₂ : M ↪[L] N₂}, 𝔨.IsStrongEmb f₁ →
    𝔨.IsStrongEmb f₂ → ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧ ∃ (g₁ : N₁ ↪[L] P)
      (g₂ : N₂ ↪[L] P), 𝔨.IsStrongEmb g₁ ∧ 𝔨.IsStrongEmb g₂ ∧ g₁.comp f₁ = g₂.comp f₂

/-- Definitional unfolding of `HasAmalgamation`. -/
theorem hasAmalgamation_def (𝔨 : StructureClass.{u, v, w} L) : HasAmalgamation 𝔨 =
    (∀ {M N₁ N₂ : Type w} [L.Structure M] [L.Structure N₁] [L.Structure N₂], 𝔨.Mem M →
      𝔨.Mem N₁ → 𝔨.Mem N₂ → ∀ {f₁ : M ↪[L] N₁} {f₂ : M ↪[L] N₂}, 𝔨.IsStrongEmb f₁ →
      𝔨.IsStrongEmb f₂ → ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧ ∃ (g₁ : N₁ ↪[L] P)
        (g₂ : N₂ ↪[L] P), 𝔨.IsStrongEmb g₁ ∧ 𝔨.IsStrongEmb g₂ ∧ g₁.comp f₁ = g₂.comp f₂) := by rfl

/-- Equivalence characterization of `HasAmalgamation`. -/
@[simp, grind =] theorem hasAmalgamation_iff (𝔨 : StructureClass.{u, v, w} L) :
    HasAmalgamation 𝔨 ↔ ∀ {M N₁ N₂ : Type w} [L.Structure M] [L.Structure N₁] [L.Structure N₂],
      𝔨.Mem M → 𝔨.Mem N₁ → 𝔨.Mem N₂ → ∀ {f₁ : M ↪[L] N₁} {f₂ : M ↪[L] N₂}, 𝔨.IsStrongEmb f₁ →
      𝔨.IsStrongEmb f₂ → ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧ ∃ (g₁ : N₁ ↪[L] P)
        (g₂ : N₂ ↪[L] P), 𝔨.IsStrongEmb g₁ ∧ 𝔨.IsStrongEmb g₂ ∧ g₁.comp f₁ = g₂.comp f₂ := by rfl

/-- An abstract structure class $\mathfrak{k}$ has the joint embedding property (JEP) when any two
members $M_1, M_2 \in K_{\mathfrak{k}}$ embed $\mathfrak{k}$-strongly into a common
$P \in K_{\mathfrak{k}}$. -/
def HasJointEmbedding (𝔨 : StructureClass.{u, v, w} L) : Prop :=
  ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂], 𝔨.Mem M₁ → 𝔨.Mem M₂ →
    ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧ ∃ (g₁ : M₁ ↪[L] P) (g₂ : M₂ ↪[L] P),
      𝔨.IsStrongEmb g₁ ∧ 𝔨.IsStrongEmb g₂

/-- Definitional unfolding of `HasJointEmbedding`. -/
theorem hasJointEmbedding_def (𝔨 : StructureClass.{u, v, w} L) : HasJointEmbedding 𝔨 =
    (∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂], 𝔨.Mem M₁ → 𝔨.Mem M₂ →
      ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧ ∃ (g₁ : M₁ ↪[L] P) (g₂ : M₂ ↪[L] P),
        𝔨.IsStrongEmb g₁ ∧ 𝔨.IsStrongEmb g₂) := by rfl

/-- Equivalence characterization of `HasJointEmbedding`. -/
@[simp, grind =] theorem hasJointEmbedding_iff (𝔨 : StructureClass.{u, v, w} L) :
    HasJointEmbedding 𝔨 ↔ ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂],
      𝔨.Mem M₁ → 𝔨.Mem M₂ → ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧
        ∃ (g₁ : M₁ ↪[L] P) (g₂ : M₂ ↪[L] P), 𝔨.IsStrongEmb g₁ ∧ 𝔨.IsStrongEmb g₂ := by rfl

/-- A pointed Galois $I$-triple $(N, f, a)$ over a base $\mathcal{L}$-structure $M$. -/
structure GaloisTriple (𝔨 : StructureClass.{u, v, w} L) (M : Type w) [L.Structure M]
    (I : Type w') : Type (max u v (w + 1) w') where
  /-- Ambient $\mathcal{L}$-structure $N \in K_{\mathfrak{k}}$ realizing the type. -/
  ambient : Type w
  /-- First-order $\mathcal{L}$-structure instance on `ambient`. -/
  str : L.Structure ambient
  /-- Proof that `ambient` belongs to $K_{\mathfrak{k}}$. -/
  mem : @StructureClass.Mem L 𝔨 ambient str
  /-- Base $\mathcal{L}$-embedding $M \hookrightarrow N$. -/
  emb : @Language.Embedding L M ambient _ str
  /-- Proof that `emb` is $\mathfrak{k}$-strong. -/
  strongEmb : @StructureClass.IsStrongEmb L 𝔨 M ambient _ str emb
  /-- Tuple of elements realizing the Galois type over $M$. -/
  tuple : I → ambient

/-- Convenience constructor for a $1$-element Galois triple over $M$. -/
@[expose] def GaloisTriple.ofElt {𝔨 : StructureClass.{u, v, w} L} {M : Type w} [L.Structure M]
    (N : Type w) [strN : L.Structure N] (hN : 𝔨.Mem N) (emb : M ↪[L] N)
    (hf : 𝔨.IsStrongEmb emb) (a : N) : GaloisTriple 𝔨 M Unit := ⟨N, strN, hN, emb, hf, fun _ ↦ a⟩

/-- The distinguished element of a $1$-element Galois triple. -/
@[expose] def GaloisTriple.elt {𝔨 : StructureClass.{u, v, w} L} {M : Type w} [L.Structure M]
    (t : GaloisTriple 𝔨 M Unit) : t.ambient := t.tuple ()

/-- Element projection of `GaloisTriple.ofElt`. -/
@[simp] theorem GaloisTriple.ofElt_elt {𝔨 : StructureClass.{u, v, w} L} {M : Type w}
    [L.Structure M] (N : Type w) [L.Structure N] (hN : 𝔨.Mem N) (emb : M ↪[L] N)
    (hf : 𝔨.IsStrongEmb emb) (a : N) : (GaloisTriple.ofElt N hN emb hf a).elt = a := rfl

/-- Ambient projection of `GaloisTriple.ofElt`. -/
@[simp] theorem GaloisTriple.ofElt_ambient {𝔨 : StructureClass.{u, v, w} L} {M : Type w}
    [L.Structure M] (N : Type w) [L.Structure N] (hN : 𝔨.Mem N) (emb : M ↪[L] N)
    (hf : 𝔨.IsStrongEmb emb) (a : N) : (GaloisTriple.ofElt N hN emb hf a).ambient = N := rfl

/-- Base-embedding projection of `GaloisTriple.ofElt`. -/
@[simp] theorem GaloisTriple.ofElt_emb {𝔨 : StructureClass.{u, v, w} L} {M : Type w}
    [L.Structure M] (N : Type w) [L.Structure N] (hN : 𝔨.Mem N) (emb : M ↪[L] N)
    (hf : 𝔨.IsStrongEmb emb) (a : N) : (GaloisTriple.ofElt N hN emb hf a).emb = emb := rfl

/-- Restriction of a Galois triple over $M$ along a $\mathfrak{k}$-strong embedding
$e : M_0 \hookrightarrow M$. -/
@[expose] def GaloisTriple.relabel {𝔨 : StructureClass.{u, v, w} L} {M₀ M : Type w}
    [L.Structure M₀] [L.Structure M] (hM₀ : 𝔨.Mem M₀) (hM : 𝔨.Mem M) {e : M₀ ↪[L] M}
    (he : 𝔨.IsStrongEmb e) {I : Type w'} (t : GaloisTriple 𝔨 M I) : GaloisTriple 𝔨 M₀ I :=
  let _ := t.str
  ⟨t.ambient, t.str, t.mem, t.emb.comp e, 𝔨.isStrongEmb_comp hM₀ hM t.mem he t.strongEmb, t.tuple⟩

/-- Ambient projection of `GaloisTriple.relabel`. -/
@[simp] theorem GaloisTriple.relabel_ambient {𝔨 : StructureClass.{u, v, w} L} {M₀ M : Type w}
    [L.Structure M₀] [L.Structure M] (hM₀ : 𝔨.Mem M₀) (hM : 𝔨.Mem M) {e : M₀ ↪[L] M}
    (he : 𝔨.IsStrongEmb e) {I : Type w'} (t : GaloisTriple 𝔨 M I) :
    (t.relabel hM₀ hM he).ambient = t.ambient := rfl

/-- Tuple projection of `GaloisTriple.relabel`. -/
@[simp] theorem GaloisTriple.relabel_tuple {𝔨 : StructureClass.{u, v, w} L} {M₀ M : Type w}
    [L.Structure M₀] [L.Structure M] (hM₀ : 𝔨.Mem M₀) (hM : 𝔨.Mem M) {e : M₀ ↪[L] M}
    (he : 𝔨.IsStrongEmb e) {I : Type w'} (t : GaloisTriple 𝔨 M I) :
    (t.relabel hM₀ hM he).tuple = t.tuple := rfl

/-- Atomic Galois-type equivalence $(N_1, f_1, a_1) \sim (N_2, f_2, a_2)$ over $M$: there exists
$P \in K_{\mathfrak{k}}$ and $\mathfrak{k}$-strong embeddings $g_1, g_2$ into $P$ commuting with
base maps and tuples. -/
def GaloisTypeEqv {𝔨 : StructureClass.{u, v, w} L} {M : Type w} [L.Structure M]
    {I : Type w'} (t₁ t₂ : GaloisTriple 𝔨 M I) : Prop :=
  let _ := t₁.str; let _ := t₂.str
  ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧ ∃ (g₁ : t₁.ambient ↪[L] P) (g₂ : t₂.ambient ↪[L] P),
    𝔨.IsStrongEmb g₁ ∧ 𝔨.IsStrongEmb g₂ ∧
    g₁.comp t₁.emb = g₂.comp t₂.emb ∧ g₁ ∘ t₁.tuple = g₂ ∘ t₂.tuple

/-- Definitional unfolding of `GaloisTypeEqv`. -/
theorem galoisTypeEqv_def {𝔨 : StructureClass.{u, v, w} L} {M : Type w} [L.Structure M]
    {I : Type w'} (t₁ t₂ : GaloisTriple 𝔨 M I) : GaloisTypeEqv t₁ t₂ =
      (let _ := t₁.str; let _ := t₂.str; ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧
        ∃ (g₁ : t₁.ambient ↪[L] P) (g₂ : t₂.ambient ↪[L] P), 𝔨.IsStrongEmb g₁ ∧
          𝔨.IsStrongEmb g₂ ∧ g₁.comp t₁.emb = g₂.comp t₂.emb ∧
          g₁ ∘ t₁.tuple = g₂ ∘ t₂.tuple) := by rfl

/-- Equivalence characterization of `GaloisTypeEqv`. -/
@[simp, grind =] theorem galoisTypeEqv_iff {𝔨 : StructureClass.{u, v, w} L} {M : Type w}
    [L.Structure M] {I : Type w'} (t₁ t₂ : GaloisTriple 𝔨 M I) : GaloisTypeEqv t₁ t₂ ↔
      let _ := t₁.str; let _ := t₂.str; ∃ (P : Type w) (_ : L.Structure P), 𝔨.Mem P ∧
        ∃ (g₁ : t₁.ambient ↪[L] P) (g₂ : t₂.ambient ↪[L] P), 𝔨.IsStrongEmb g₁ ∧
          𝔨.IsStrongEmb g₂ ∧ g₁.comp t₁.emb = g₂.comp t₂.emb ∧
          g₁ ∘ t₁.tuple = g₂ ∘ t₂.tuple := by rfl

/-- Reflexivity of `GaloisTypeEqv`. -/
theorem galoisTypeEqv_refl {𝔨 : StructureClass.{u, v, w} L} {M : Type w} [L.Structure M]
    {I : Type w'} (t : GaloisTriple 𝔨 M I) : GaloisTypeEqv t t :=
  let _ := t.str; ⟨t.ambient, t.str, t.mem, Embedding.refl L _, Embedding.refl L _,
    𝔨.isStrongEmb_refl t.mem, 𝔨.isStrongEmb_refl t.mem, rfl, rfl⟩

/-- Symmetry of `GaloisTypeEqv`. -/
theorem galoisTypeEqv_symm {𝔨 : StructureClass.{u, v, w} L} {M : Type w} [L.Structure M]
    {I : Type w'} {t₁ t₂ : GaloisTriple 𝔨 M I} (h : GaloisTypeEqv t₁ t₂) : GaloisTypeEqv t₂ t₁ :=
  let _ := t₁.str; let _ := t₂.str; let ⟨P, sP, hP, g₁, g₂, hg₁, hg₂, he, ht⟩ := h
  ⟨P, sP, hP, g₂, g₁, hg₂, hg₁, he.symm, ht.symm⟩

/-- Transitivity of `GaloisTypeEqv` under `HasAmalgamation`. -/
theorem galoisTypeEqv_trans {𝔨 : StructureClass.{u, v, w} L} (hAP : HasAmalgamation 𝔨)
    {M : Type w} [L.Structure M] {I : Type w'} {t₁ t₂ t₃ : GaloisTriple 𝔨 M I}
    (h₁₂ : GaloisTypeEqv t₁ t₂) (h₂₃ : GaloisTypeEqv t₂ t₃) : GaloisTypeEqv t₁ t₃ := by
  let _ := t₁.str; let _ := t₂.str; let _ := t₃.str
  obtain ⟨P₁₂, _, hP₁₂, g₁, g₂, hg₁, hg₂, he₁₂, ht₁₂⟩ := h₁₂
  obtain ⟨P₂₃, _, hP₂₃, h₂, h₃, hh₂, hh₃, he₂₃, ht₂₃⟩ := h₂₃
  obtain ⟨Q, strQ, hQ, k₁, k₂, hk₁, hk₂, hc⟩ := hAP t₂.mem hP₁₂ hP₂₃ hg₂ hh₂
  refine ⟨Q, strQ, hQ, k₁.comp g₁, k₂.comp h₃, 𝔨.isStrongEmb_comp t₁.mem hP₁₂ hQ hg₁ hk₁,
    𝔨.isStrongEmb_comp t₃.mem hP₂₃ hQ hh₃ hk₂, ?_, ?_⟩
  · ext x; exact (congrArg k₁ (DFunLike.congr_fun he₁₂ x)).trans
      ((DFunLike.congr_fun hc (t₂.emb x)).trans (congrArg k₂ (DFunLike.congr_fun he₂₃ x)))
  · funext i; exact (congrArg k₁ (congrFun ht₁₂ i)).trans
      ((DFunLike.congr_fun hc (t₂.tuple i)).trans (congrArg k₂ (congrFun ht₂₃ i)))

/-- `GaloisTypeEqv` is preserved under restriction to a smaller base along a strong embedding. -/
theorem GaloisTypeEqv.relabel {𝔨 : StructureClass.{u, v, w} L} {M₀ M : Type w}
    [L.Structure M₀] [L.Structure M] (hM₀ : 𝔨.Mem M₀) (hM : 𝔨.Mem M) {e : M₀ ↪[L] M}
    (he : 𝔨.IsStrongEmb e) {I : Type w'} {t₁ t₂ : GaloisTriple 𝔨 M I} (h : GaloisTypeEqv t₁ t₂) :
    GaloisTypeEqv (t₁.relabel hM₀ hM he) (t₂.relabel hM₀ hM he) :=
  let _ := t₁.str; let _ := t₂.str; let ⟨P, sP, hP, g₁, g₂, hg₁, hg₂, hemb, ht⟩ := h
  ⟨P, sP, hP, g₁, g₂, hg₁, hg₂, by ext x; exact DFunLike.congr_fun hemb (e x), ht⟩

end GaloisTypes

/-! ### 2. Galois Saturation, Model Homogeneity, and Universality -/

section Definitions

variable {L : Language.{u, v}}

/-- A structure $N \in K_{\mathfrak{k}}$ is $\kappa$-Galois saturated when every Galois $1$-type
over every strong base $M \in K_{\mathfrak{k}}$ with $|M| < \kappa$ in $N$ is realized in $N$. -/
def IsGaloisSaturated (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : Prop :=
  ∃ hN : 𝔨.Mem N, ∀ {M : Type w} [L.Structure M], 𝔨.Mem M → #M < κ →
    ∀ {f : M ↪[L] N} (hf : 𝔨.IsStrongEmb f) (t : GaloisTriple 𝔨 M Unit),
      ∃ b : N, GaloisTypeEqv (GaloisTriple.ofElt N hN f hf b) t

/-- Definitional unfolding of `IsGaloisSaturated`. -/
theorem isGaloisSaturated_def (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : IsGaloisSaturated 𝔨 κ N = (∃ hN : 𝔨.Mem N, ∀ {M : Type w}
      [L.Structure M], 𝔨.Mem M → #M < κ → ∀ {f : M ↪[L] N} (hf : 𝔨.IsStrongEmb f)
        (t : GaloisTriple 𝔨 M Unit), ∃ b : N, GaloisTypeEqv (GaloisTriple.ofElt N hN f hf b) t) :=
  by rfl

/-- Equivalence characterization of `IsGaloisSaturated`. -/
@[simp, grind =] theorem isGaloisSaturated_iff (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : IsGaloisSaturated 𝔨 κ N ↔ ∃ hN : 𝔨.Mem N, ∀ {M : Type w}
      [L.Structure M], 𝔨.Mem M → #M < κ → ∀ {f : M ↪[L] N} (hf : 𝔨.IsStrongEmb f)
        (t : GaloisTriple 𝔨 M Unit), ∃ b : N, GaloisTypeEqv (GaloisTriple.ofElt N hN f hf b) t :=
  by rfl

/-- Every $\kappa$-Galois saturated structure in $\mathfrak{k}$ belongs to $K_{\mathfrak{k}}$. -/
theorem IsGaloisSaturated.mem {𝔨 : StructureClass.{u, v, w} L} {κ : Cardinal.{w}}
    {N : Type w} [L.Structure N] (h : IsGaloisSaturated 𝔨 κ N) : 𝔨.Mem N :=
  ((isGaloisSaturated_iff _ _ _).mp h).1

/-- Downward monotonicity of `IsGaloisSaturated` in the saturation cardinal $\kappa$. -/
theorem IsGaloisSaturated.mono {𝔨 : StructureClass.{u, v, w} L} {κ₁ κ₂ : Cardinal.{w}}
    {N : Type w} [L.Structure N] (hle : κ₁ ≤ κ₂) (h : IsGaloisSaturated 𝔨 κ₂ N) :
    IsGaloisSaturated 𝔨 κ₁ N :=
  let ⟨hN, hs⟩ := (isGaloisSaturated_iff _ _ _).mp h
  (isGaloisSaturated_iff _ _ _).mpr ⟨hN, fun {_} _ hM hc {_} hf t ↦ hs hM (hc.trans_le hle) hf t⟩

/-- Characterization of `IsGaloisSaturated` using $\mathfrak{k}$-strong substructures of $N$. -/
theorem isGaloisSaturated_iff_strongSub (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : IsGaloisSaturated 𝔨 κ N ↔
      ∃ hN : 𝔨.Mem N, ∀ (S : L.Substructure N) (hS : 𝔨.StrongSub S), #S < κ →
        ∀ (t : GaloisTriple 𝔨 S Unit),
          ∃ b : N, GaloisTypeEqv (GaloisTriple.ofElt N hN S.subtype hS.2 b) t := by
  rw [isGaloisSaturated_iff]
  refine ⟨fun ⟨hN, hs⟩ ↦ ⟨hN, fun S hS hc t ↦ hs hS.1 hc hS.2 t⟩, fun ⟨hN, hs⟩ ↦ ⟨hN, ?_⟩⟩
  intro M _ hM hc f hf t; let S := f.toHom.range
  have hS := (𝔨.isStrongEmb_iff_strongSub_range hM hN f).mp hf
  obtain ⟨b, P, sP, hP, g₁, g₂, hg₁, hg₂, hemb, ht⟩ :=
    hs S hS ((Cardinal.mk_congr f.equivRange.symm.toEquiv).trans_lt hc)
      (t.relabel hS.mem hM (𝔨.isStrongEmb_equiv hS.mem f.equivRange.symm))
  refine ⟨b, P, sP, hP, g₁, g₂, hg₁, hg₂, ?_, ht⟩; ext x
  have hx := DFunLike.congr_fun hemb (f.equivRange x)
  change g₁ (f x) = g₂ (t.emb (f.equivRange.symm (f.equivRange x))) at hx
  rwa [f.equivRange.symm_apply_apply] at hx

/-- A structure $N \in K_{\mathfrak{k}}$ is $\kappa$-model homogeneous when every strong
embedding $M \hookrightarrow N$ extends along every strong extension $M \hookrightarrow M'$
with $|M'| < \kappa$. -/
def IsModelHomogeneous (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : Prop :=
  𝔨.Mem N ∧ ∀ {M M' : Type w} [L.Structure M] [L.Structure M'],
    𝔨.Mem M → 𝔨.Mem M' → #M' < κ → ∀ {f : M ↪[L] M'} {h : M ↪[L] N},
      𝔨.IsStrongEmb f → 𝔨.IsStrongEmb h → ∃ g : M' ↪[L] N, 𝔨.IsStrongEmb g ∧ g.comp f = h

/-- Definitional unfolding of `IsModelHomogeneous`. -/
theorem isModelHomogeneous_def (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : IsModelHomogeneous 𝔨 κ N = (𝔨.Mem N ∧ ∀ {M M' : Type w}
      [L.Structure M] [L.Structure M'], 𝔨.Mem M → 𝔨.Mem M' → #M' < κ →
        ∀ {f : M ↪[L] M'} {h : M ↪[L] N}, 𝔨.IsStrongEmb f → 𝔨.IsStrongEmb h →
          ∃ g : M' ↪[L] N, 𝔨.IsStrongEmb g ∧ g.comp f = h) := by rfl

/-- Equivalence characterization of `IsModelHomogeneous`. -/
@[simp, grind =] theorem isModelHomogeneous_iff (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : IsModelHomogeneous 𝔨 κ N ↔ 𝔨.Mem N ∧ ∀ {M M' : Type w}
      [L.Structure M] [L.Structure M'], 𝔨.Mem M → 𝔨.Mem M' → #M' < κ →
        ∀ {f : M ↪[L] M'} {h : M ↪[L] N}, 𝔨.IsStrongEmb f → 𝔨.IsStrongEmb h →
          ∃ g : M' ↪[L] N, 𝔨.IsStrongEmb g ∧ g.comp f = h := by rfl

/-- Every $\kappa$-model-homogeneous structure in $\mathfrak{k}$ belongs to $K_{\mathfrak{k}}$. -/
theorem IsModelHomogeneous.mem {𝔨 : StructureClass.{u, v, w} L} {κ : Cardinal.{w}}
    {N : Type w} [L.Structure N] (h : IsModelHomogeneous 𝔨 κ N) : 𝔨.Mem N :=
  ((isModelHomogeneous_iff _ _ _).mp h).1

/-- Downward monotonicity of `IsModelHomogeneous` in the homogeneity cardinal $\kappa$. -/
theorem IsModelHomogeneous.mono {𝔨 : StructureClass.{u, v, w} L} {κ₁ κ₂ : Cardinal.{w}}
    {N : Type w} [L.Structure N] (hle : κ₁ ≤ κ₂) (h : IsModelHomogeneous 𝔨 κ₂ N) :
    IsModelHomogeneous 𝔨 κ₁ N :=
  let ⟨hN, hh⟩ := (isModelHomogeneous_iff _ _ _).mp h
  (isModelHomogeneous_iff _ _ _).mpr ⟨hN, fun {_ _} _ _ hM hM' hc {_ _} hf ↦
    hh hM hM' (hc.trans_le hle) hf⟩

/-- Characterization of `IsModelHomogeneous` using $\mathfrak{k}$-strong substructures of $N$. -/
theorem isModelHomogeneous_iff_strongSub (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : IsModelHomogeneous 𝔨 κ N ↔
      𝔨.Mem N ∧ ∀ (S : L.Substructure N) {M' : Type w} [L.Structure M'],
        𝔨.StrongSub S → 𝔨.Mem M' → #M' < κ → ∀ {f : S ↪[L] M'}, 𝔨.IsStrongEmb f →
        ∃ g : M' ↪[L] N, 𝔨.IsStrongEmb g ∧ g.comp f = S.subtype := by
  rw [isModelHomogeneous_iff]
  refine ⟨fun ⟨hN, hh⟩ ↦ ⟨hN, fun S M' _ hS hM' hc f hf ↦ hh hS.1 hM' hc hf hS.2⟩,
    fun ⟨hN, hs⟩ ↦ ⟨hN, fun {M M'} _ _ hM hM' hc {f h} hf hh ↦ ?_⟩⟩
  let S := h.toHom.range; have hS := (𝔨.isStrongEmb_iff_strongSub_range hM hN h).mp hh
  obtain ⟨g, hg, hgf'⟩ := hs S hS hM' hc (f := f.comp h.equivRange.symm.toEmbedding)
    (𝔨.isStrongEmb_comp hS.1 hM hM' (𝔨.isStrongEmb_equiv hS.1 h.equivRange.symm) hf)
  refine ⟨g, hg, ?_⟩; ext x; have hx := DFunLike.congr_fun hgf' (h.equivRange x)
  change g (f (h.equivRange.symm (h.equivRange x))) = S.subtype (h.equivRange x) at hx
  simpa [Embedding.equivRange_apply, Equiv.symm_apply_apply] using hx

/-- A structure $N \in K_{\mathfrak{k}}$ is $\kappa$-universal in $\mathfrak{k}$ when every
$M \in K_{\mathfrak{k}}$ of cardinality $\le \kappa$ strongly embeds into $N$. -/
def IsUniversalModel (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : Prop :=
  𝔨.Mem N ∧ ∀ {M : Type w} [L.Structure M], 𝔨.Mem M → #M ≤ κ → ∃ f : M ↪[L] N, 𝔨.IsStrongEmb f

/-- Definitional unfolding of `IsUniversalModel`. -/
theorem isUniversalModel_def (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : IsUniversalModel 𝔨 κ N = (𝔨.Mem N ∧ ∀ {M : Type w}
      [L.Structure M], 𝔨.Mem M → #M ≤ κ → ∃ f : M ↪[L] N, 𝔨.IsStrongEmb f) := by rfl

/-- Equivalence characterization of `IsUniversalModel`. -/
@[simp, grind =] theorem isUniversalModel_iff (𝔨 : StructureClass.{u, v, w} L) (κ : Cardinal.{w})
    (N : Type w) [L.Structure N] : IsUniversalModel 𝔨 κ N ↔ 𝔨.Mem N ∧ ∀ {M : Type w}
      [L.Structure M], 𝔨.Mem M → #M ≤ κ → ∃ f : M ↪[L] N, 𝔨.IsStrongEmb f := by rfl

/-- Every $\kappa$-universal model belongs to $K_{\mathfrak{k}}$. -/
theorem IsUniversalModel.mem {𝔨 : StructureClass.{u, v, w} L} {κ : Cardinal.{w}}
    {N : Type w} [L.Structure N] (h : IsUniversalModel 𝔨 κ N) : 𝔨.Mem N :=
  ((isUniversalModel_iff _ _ _).mp h).1

/-- Downward monotonicity of `IsUniversalModel` in the cardinality bound $\kappa$. -/
theorem IsUniversalModel.mono {𝔨 : StructureClass.{u, v, w} L} {κ₁ κ₂ : Cardinal.{w}}
    {N : Type w} [L.Structure N] (hle : κ₁ ≤ κ₂) (h : IsUniversalModel 𝔨 κ₂ N) :
    IsUniversalModel 𝔨 κ₁ N :=
  let ⟨hN, hu⟩ := (isUniversalModel_iff _ _ _).mp h
  (isUniversalModel_iff _ _ _).mpr ⟨hN, fun {_} _ hM hc ↦ hu hM (hc.trans hle)⟩

/-- A $\kappa$-universal model witnesses `StructureClass.HasUniversalPair` at `embedCard ≤ κ`. -/
theorem IsUniversalModel.hasUniversalPair {𝔨 : StructureClass.{u, v, w} L}
    {κ embedCard : Cardinal.{w}} {N : Type w} [L.Structure N]
    (h : IsUniversalModel 𝔨 κ N) (hle : embedCard ≤ κ) : 𝔨.HasUniversalPair 𝔨 embedCard (#N) :=
  let ⟨hN, hu⟩ := (isUniversalModel_iff _ _ _).mp h
  HasUniversalPair.of_universal N hN le_rfl fun _ _ hM hc ↦ hu hM (hc.trans_le hle)

end Definitions

/-! ### 3. Equivalence Between Galois Saturation and Model Homogeneity -/

section Equivalence

variable {L : Language.{u, v}}

/-- **Model homogeneity implies Galois saturation**: in any AEC with amalgamation and $\kappa >
\mathrm{ls} \ge \aleph_0$, every $\kappa$-model-homogeneous model is $\kappa$-Galois saturated. -/
theorem IsModelHomogeneous.isGaloisSaturated {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hAP : HasAmalgamation 𝔨) {N : Type w} [L.Structure N]
    (hHom : IsModelHomogeneous 𝔨 κ N) : IsGaloisSaturated 𝔨 κ N := by
  obtain ⟨hN, hhom⟩ := (isModelHomogeneous_iff _ _ _).mp hHom
  refine (isGaloisSaturated_iff _ _ _).mpr ⟨hN, fun {M} _ hM hc {f} hf t ↦ ?_⟩
  let _ := t.str; let A : Set t.ambient := range t.emb ∪ {t.elt}
  have hAc : #A < κ := (mk_union_le _ _).trans_lt <| add_lt_of_lt (hls.trans hκ.le)
    (mk_range_le.trans_lt hc) (by rw [mk_singleton]; exact (one_lt_aleph0.trans_le hls).trans hκ)
  obtain ⟨M', hAM', hM's, hM'c⟩ := hAEC.hasLSNumber t.ambient t.mem A
  have hRL : t.emb.toHom.range ≤ M' := fun _ ⟨x, hx⟩ ↦ hx ▸ hAM' (Or.inl ⟨x, rfl⟩)
  have hRS := (𝔨.isStrongEmb_iff_strongSub_range hM t.mem t.emb).mp t.strongEmb
  let f' : M ↪[L] M' := (Substructure.inclusion hRL).comp t.emb.equivRange.toEmbedding
  obtain ⟨g, hg, hgf⟩ := hhom hM hM's.1 (hM'c.trans_lt (max_lt hAc hκ))
    (𝔨.isStrongEmb_comp hM hRS.1 hM's.1 (𝔨.isStrongEmb_equiv hM t.emb.equivRange)
      (hAEC.hasCoherence t.mem hRL hRS hM's)) hf
  obtain ⟨P, sP, hP, g₁, g₂, hg₁, hg₂, hc⟩ := hAP hM's.1 hN t.mem hg hM's.2
  refine ⟨g ⟨t.elt, hAM' (Or.inr rfl)⟩, P, sP, hP, g₁, g₂, hg₁, hg₂, ?_, funext fun _ ↦
    DFunLike.congr_fun hc ⟨t.elt, hAM' (Or.inr rfl)⟩⟩
  ext x; exact (congrArg g₁ (DFunLike.congr_fun hgf x).symm).trans (DFunLike.congr_fun hc (f' x))

private lemma lsInsertCard {ls μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ) (hls : ls ≤ μ) {α : Type w}
    {S : Set α} (hS : #S ≤ μ) (a : α) {T : Set α} (hT : #T ≤ max (#(insert a S : Set α)) ls) :
    #T ≤ μ := hT.trans <| max_le (mk_insert_le.trans <|
  (add_le_add hS (one_le_aleph0.trans hμ)).trans (add_eq_self hμ).le) hls
private lemma card_sum_le_of_le {ι : Type w} {f : ι → Type w} {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ)
    (hι : #ι ≤ μ) (hf : ∀ i, #(f i) ≤ μ) : (Cardinal.sum fun i ↦ #(f i)) ≤ μ :=
  (sum_le_sum _ (fun _ ↦ μ) hf).trans <|
    by rw [sum_const']; exact (mul_le_mul' hι le_rfl).trans (mul_eq_self hμ).le
private lemma card_iSup_sub_le {A : Type w} [L.Structure A] {ι : Type w} [LinearOrder ι]
    [Nonempty ι] {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ) (hι : #ι ≤ μ) (S : ι →o L.Substructure A)
    (hS : ∀ i, #(S i) ≤ μ) : #(⨆ i, S i : L.Substructure A) ≤ μ := by
  have hU : ((⨆ i, S i : L.Substructure A) : Set A) = ⋃ i, (S i : Set A) :=
    Set.ext fun _ ↦ by simp [Substructure.mem_iSup_of_directed S.monotone.directed_le]
  change #((⨆ i, S i : L.Substructure A) : Set A) ≤ μ; rw [hU]
  exact mk_iUnion_le_sum_mk.trans (card_sum_le_of_le hμ hι hS)
private lemma lower_eq_univ_of_maximal {α β : Type*} [LinearOrder β] [WellFoundedLT β]
    {r : α → α → Prop} (dom : α → Set β) (hlow : ∀ a, IsLowerSet (dom a))
    (hr : ∀ a b, r a b → dom a ⊆ dom b) {m : α} (hmax : ∀ a, r m a → r a m)
    (hext : ∀ (a : α) (c : β), dom a = Iio c → ∃ a', r a a' ∧ c ∈ dom a') : dom m = Set.univ := by
  by_contra hne; let c := WellFoundedLT.min (dom m)ᶜ (nonempty_compl.mpr hne)
  have hc := WellFounded.min_mem wellFounded_lt (dom m)ᶜ (nonempty_compl.mpr hne)
  obtain ⟨m', hmm', hcm'⟩ := hext m c (Set.ext fun x ↦ ⟨fun hx ↦ lt_of_not_ge fun hcx ↦
    hc (hlow m hcx hx), fun hx ↦ by_contra fun hxn ↦
      not_lt.mpr (WellFoundedLT.min_le (s := (dom m)ᶜ) hxn) hx⟩)
  exact hc ((hr _ _ (hmax m' hmm')) hcm')
private lemma chain_isLower {α β : Type*} [Preorder β] (dom : α → Set β)
    (hl : ∀ a, IsLowerSet (dom a)) (c : Set α) : IsLowerSet (⋃ s ∈ c, dom s) :=
  fun _ _ hij hj ↦ let ⟨s, hs, hjs⟩ := mem_iUnion₂.mp hj; mem_iUnion₂.mpr ⟨s, hs, hl s hij hjs⟩
private noncomputable def chainWit {α β : Type*} (dom : α → Set β) (c : Set α)
    (hne : c.Nonempty) (i : β) : α :=
  @dite _ (i ∈ ⋃ s ∈ c, dom s) (Classical.propDecidable _)
    (fun hi ↦ (mem_iUnion₂.mp hi).choose) fun _ ↦ hne.some
private lemma chainWit_spec {α β : Type*} (dom : α → Set β) {c : Set α} (hne : c.Nonempty)
    {i : β} (hi : i ∈ ⋃ s ∈ c, dom s) :
    chainWit dom c hne i ∈ c ∧ i ∈ dom (chainWit dom c hne i) := by
  let h := (mem_iUnion₂.mp hi).choose_spec; dsimp only [chainWit]; rw [dite_eq_left hi]
  exact ⟨h.fst, h.snd⟩
private lemma iSup_strongEmb_of_compatible {𝔨 : StructureClass.{u, v, w} L} {ls : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) {ι : Type w} [LinearOrder ι] [Nonempty ι] {A B : Type w} [L.Structure A]
    [L.Structure B] (hA : 𝔨.Mem A) (hB : 𝔨.Mem B) (S : ι →o L.Substructure A)
    (hS : ∀ i, 𝔨.StrongSub (S i)) (g : ∀ i, S i ↪[L] B) (hg : ∀ i, 𝔨.IsStrongEmb (g i))
    (hcompat : ∀ i j hij x, g j (Substructure.inclusion (S.monotone hij) x) = g i x) :
    ∃ F : (⨆ i, S i : L.Substructure A) ↪[L] B,
      𝔨.IsStrongEmb F ∧ ∀ i, F.comp (Substructure.inclusion (le_iSup S i)) = g i := by
  let eSup := Language.DirectLimit.Equiv_iSup S
  let fS (i j : ι) (h : i ≤ j) := Substructure.inclusion (S.monotone h)
  have hcoh i j (h : i ≤ j) := hAEC.hasCoherence hA (S.monotone h) (hS i) (hS j)
  have hDL := (IsAEC.hasDirectLimit hAEC (fun i ↦ (hS i).mem) hcoh).1
  let lift_g := Language.DirectLimit.lift L ι (fun i ↦ S i) fS g hcompat
  have hlift := IsAEC.isStrongEmb_directLimit_lift hAEC (fun i ↦ (hS i).mem) hcoh hB g hcompat hg
  have hSup := hAEC.hasChainUnion.2 S.monotone hA hS
  refine ⟨lift_g.comp eSup.symm.toEmbedding, 𝔨.isStrongEmb_comp hSup.mem hDL hB
    (𝔨.isStrongEmb_equiv hSup.mem eSup.symm) hlift, fun i ↦ ?_⟩
  ext x; change lift_g (eSup.symm (Substructure.inclusion (le_iSup S i) x)) = g i x
  rw [Language.DirectLimit.Equiv_isup_symm_inclusion_apply]
  exact Language.DirectLimit.lift_of (L := L) (G := fun j ↦ ↥(S j)) (f := fS) g hcompat x
private def bCast {A B : Bundled.{w} L.Structure} (h : A = B) (x : A) : B :=
  cast (congrArg Bundled.α h) x
private lemma bCast_trans {A B C : Bundled.{w} L.Structure} (h₁ : A = B) (h₂ : B = C) (x : A) :
    bCast h₂ (bCast h₁ x) = bCast (h₁.trans h₂) x := by subst_vars; rfl
private def eCast {A₁ A₂ B₁ B₂ : Bundled.{w} L.Structure} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : A₁ ↪[L] B₁) : A₂ ↪[L] B₂ := by subst_vars; exact f
private def cCast {M : Type w} [L.Structure M] {B₁ B₂ : Bundled.{w} L.Structure} (hB : B₁ = B₂)
    (f : M ↪[L] B₁) : M ↪[L] B₂ := by subst hB; exact f
private lemma eCast_trans {A₁ A₂ A₃ B₁ B₂ B₃ : Bundled.{w} L.Structure} (hA₁ : A₁ = A₂)
    (hA₂ : A₂ = A₃) (hB₁ : B₁ = B₂) (hB₂ : B₂ = B₃) (f : A₁ ↪[L] B₁) :
    eCast hA₂ hB₂ (eCast hA₁ hB₁ f) = eCast (hA₁.trans hA₂) (hB₁.trans hB₂) f := by subst_vars; rfl
private lemma eCast_comp {A₁ A₂ B₁ B₂ C₁ C₂ : Bundled.{w} L.Structure} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (hC : C₁ = C₂) (g : B₁ ↪[L] C₁) (f : A₁ ↪[L] B₁) :
    eCast hA hC (g.comp f) = (eCast hB hC g).comp (eCast hA hB f) := by subst_vars; rfl
private lemma eCast_apply {A₁ A₂ B₁ B₂ : Bundled.{w} L.Structure} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : A₁ ↪[L] B₁) (x : A₁) : eCast hA hB f (bCast hA x) = bCast hB (f x) := by subst_vars; rfl
private lemma cCast_apply {M : Type w} [L.Structure M] {B₁ B₂ : Bundled.{w} L.Structure}
    (hB : B₁ = B₂) (f : M ↪[L] B₁) (x : M) : cCast hB f x = bCast hB (f x) := by subst_vars; rfl
private lemma strong_eCast (𝔨 : StructureClass.{u, v, w} L) {A₁ A₂ B₁ B₂ : Bundled.{w} L.Structure}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (f : A₁ ↪[L] B₁) :
    𝔨.IsStrongEmb (eCast hA hB f) ↔ 𝔨.IsStrongEmb f := by subst_vars; rfl
private lemma eCast_refl {A B : Bundled.{w} L.Structure} (h : B = A) :
    eCast h.symm h.symm (Embedding.refl L A) = Embedding.refl L B := by subst h; rfl
private lemma strong_cCast (𝔨 : StructureClass.{u, v, w} L) {M : Type w} [L.Structure M]
    {B₁ B₂ : Bundled.{w} L.Structure} (hB : B₁ = B₂) (f : M ↪[L] B₁) :
    𝔨.IsStrongEmb (cCast hB f) ↔ 𝔨.IsStrongEmb f := by subst hB; rfl
private def subEqEquiv {N : Type w} [L.Structure N] {S₁ S₂ : L.Substructure N} (h : S₁ = S₂) :
    S₁ ≃[L] S₂ := ⟨⟨Substructure.inclusion h.le, Substructure.inclusion h.symm.le,
  fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
private lemma strong_subCast {𝔨 : StructureClass.{u, v, w} L} {N : Type w} [L.Structure N]
    {S₁ S₂ : L.Substructure N} (hS : S₁ = S₂) {B : Type w} [L.Structure B] (hS₂ : 𝔨.Mem S₂)
    (hB : 𝔨.Mem B) {f : S₂ ↪[L] B} (hf : 𝔨.IsStrongEmb f) :
    𝔨.IsStrongEmb (f.comp (Substructure.inclusion hS.le)) :=
  𝔨.isStrongEmb_comp (hS ▸ hS₂) hS₂ hB (𝔨.isStrongEmb_equiv (hS ▸ hS₂) (subEqEquiv hS)) hf
private noncomputable def absorbBot (θ : Ordinal.{w}) : (θ + 1).ToType :=
  Ordinal.ToType.mk ⟨0, (zero_lt_one : (0 : Ordinal.{w}) < 1).trans_le le_add_self⟩
private noncomputable def absorbTop (θ : Ordinal.{w}) : (θ + 1).ToType :=
  Ordinal.ToType.mk ⟨θ, Order.succ_eq_add_one θ ▸ Order.lt_succ θ⟩
private lemma absorbBot_le (θ : Ordinal.{w}) (x : (θ + 1).ToType) : absorbBot θ ≤ x :=
  (Ordinal.ToType.mk (o := θ + 1)).apply_symm_apply x ▸
    (Ordinal.ToType.mk (o := θ + 1)).monotone (Subtype.mk_le_mk.mpr (zero_le : _ ≤ _))
private lemma le_absorbTop (θ : Ordinal.{w}) (x : (θ + 1).ToType) : x ≤ absorbTop θ :=
  (Ordinal.ToType.mk (o := θ + 1)).apply_symm_apply x ▸ (Ordinal.ToType.mk (o := θ + 1)).monotone
    (Subtype.mk_le_mk.mpr (Order.lt_succ_iff.mp <| (Order.succ_eq_add_one θ).symm ▸
      ((Ordinal.ToType.mk (o := θ + 1)).symm x).2))
private lemma absorb_lt_top_iff (θ : Ordinal.{w}) (x : (θ + 1).ToType) :
    x < absorbTop θ ↔ ((Ordinal.ToType.mk (o := θ + 1)).symm x).1 < θ := by
  obtain ⟨⟨ξ, hξ⟩, rfl⟩ := (Ordinal.ToType.mk (o := θ + 1)).surjective x; simp [absorbTop]
private lemma card_absorbIdx_le {M' : Type w} {ls : Cardinal.{w}} (hls : ℵ₀ ≤ ls) :
    #(((#M').ord + 1).ToType) ≤ max #M' ls := by
  rw [mk_toType, Ordinal.card_add_one, card_ord]; have hμ : ℵ₀ ≤ max #M' ls := hls.trans
    (le_max_right _ _); exact (add_le_add (le_max_left _ _) (one_le_aleph0.trans hμ)).trans
      (add_eq_self hμ).le
private abbrev AIdx (M' : Type w) := ((#M').ord + 1).ToType
private abbrev ToIdx (M' : Type w) := ∀ p : AIdx M', p < absorbTop (#M').ord → M'
private structure AbsorbSeg (𝔨 : StructureClass.{u, v, w} L) {N M' : Type w} [L.Structure N]
    [instM' : L.Structure M'] (μ : Cardinal.{w}) (N₀ : L.Substructure N) (ι₀ : N₀ ↪[L] M')
    (toIdx : ToIdx M') where
  dom : Set (AIdx M')
  isLower : IsLowerSet dom
  bot_mem : absorbBot (#M').ord ∈ dom
  Nsub : AIdx M' → L.Substructure N
  Nsub_strong : ∀ i ∈ dom, 𝔨.StrongSub (Nsub i)
  Nsub_mono : ∀ ⦃i j⦄, j ∈ dom → i ≤ j → Nsub i ≤ Nsub j
  Mmod : AIdx M' → Bundled.{w} L.Structure
  Mmod_mem : ∀ i ∈ dom, 𝔨.Mem (Mmod i)
  Mmod_card : ∀ i ∈ dom, #(Mmod i) ≤ μ
  embM : ∀ i j, j ∈ dom → i ≤ j → Mmod i ↪[L] Mmod j
  embM_strong : ∀ i j (hj : j ∈ dom) (hij : i ≤ j), 𝔨.IsStrongEmb (embM i j hj hij)
  embM_refl : ∀ i (hi : i ∈ dom), embM i i hi le_rfl = Embedding.refl L (Mmod i)
  embM_comp : ∀ ⦃i j k⦄ (hk : k ∈ dom) (hij : i ≤ j) (hjk : j ≤ k),
    (embM j k hk hjk).comp (embM i j (isLower hjk hk) hij) = embM i k hk (hij.trans hjk)
  iota : ∀ i, i ∈ dom → Nsub i ↪[L] Mmod i
  iota_strong : ∀ i (hi : i ∈ dom), 𝔨.IsStrongEmb (iota i hi)
  iota_comm : ∀ ⦃i j⦄ (hj : j ∈ dom) (hij : i ≤ j), (iota j hj).comp
    (Substructure.inclusion (Nsub_mono hj hij)) = (embM i j hj hij).comp (iota i (isLower hij hj))
  base_Nsub : Nsub (absorbBot (#M').ord) = N₀
  base_Mmod : Mmod (absorbBot (#M').ord) = ⟨M', instM'⟩
  base_iota : ∀ x : N₀, bCast base_Mmod
    (iota (absorbBot (#M').ord) bot_mem (Substructure.inclusion base_Nsub.ge x)) = ι₀ x
  absorbed : ∀ ⦃p q⦄ (hq : q ∈ dom), p < q → ∀ (hp : p < absorbTop (#M').ord),
    ∃ y : Nsub q, iota q hq y = embM (absorbBot (#M').ord) q hq (absorbBot_le _ q)
      (bCast base_Mmod.symm (toIdx p hp))
section AbsorbSegSection
variable {𝔨 : StructureClass.{u, v, w} L} {N M' : Type w} [L.Structure N] [L.Structure M']
  {N₀ : L.Substructure N} {ι₀ : N₀ ↪[L] M'}
private def AbsorbSeg.le {μ : Cardinal.{w}} {toIdx : ToIdx M'}
    (s₁ s₂ : AbsorbSeg 𝔨 μ N₀ ι₀ toIdx) : Prop :=
  ∃ (hdom : s₁.dom ⊆ s₂.dom) (hN : ∀ i ∈ s₁.dom, s₁.Nsub i = s₂.Nsub i)
    (hM : ∀ i ∈ s₁.dom, s₁.Mmod i = s₂.Mmod i),
    (∀ ⦃i j⦄ (hj : j ∈ s₁.dom) (hij : i ≤ j), eCast (hM i (s₁.isLower hij hj)) (hM j hj)
      (s₁.embM i j hj hij) = s₂.embM i j (hdom hj) hij) ∧ (∀ i (hi : i ∈ s₁.dom)
        (x : s₁.Nsub i), bCast (hM i hi) (s₁.iota i hi x) =
          s₂.iota i (hdom hi) ⟨x.1, (hN i hi).le x.2⟩)
private lemma AbsorbSeg.le_trans {μ : Cardinal.{w}} {toIdx : ToIdx M'}
    {s₁ s₂ s₃ : AbsorbSeg 𝔨 μ N₀ ι₀ toIdx} (h₁₂ : s₁.le s₂) (h₂₃ : s₂.le s₃) : s₁.le s₃ := by
  rcases h₁₂ with ⟨hd₁₂, hN₁₂, hM₁₂, he₁₂, hi₁₂⟩; rcases h₂₃ with ⟨hd₂₃, hN₂₃, hM₂₃, he₂₃, hi₂₃⟩
  refine ⟨hd₁₂.trans hd₂₃, fun i hi ↦ (hN₁₂ i hi).trans (hN₂₃ i (hd₁₂ hi)),
    fun i hi ↦ (hM₁₂ i hi).trans (hM₂₃ i (hd₁₂ hi)), fun i j hj hij ↦ ?_, fun i hi x ↦ ?_⟩
  · let hi₁ := s₁.isLower hij hj; rw [← eCast_trans (hM₁₂ i hi₁) (hM₂₃ i (hd₁₂ hi₁)) (hM₁₂ j hj)
      (hM₂₃ j (hd₁₂ hj)), he₁₂ hj hij, he₂₃ (hd₁₂ hj) hij]
  · exact (bCast_trans _ _ _).symm.trans <|
      (congrArg (bCast (hM₂₃ i (hd₁₂ hi))) (hi₁₂ i hi x)).trans (hi₂₃ i (hd₁₂ hi) _)
private lemma AbsorbSeg.chain_agree {μ : Cardinal.{w}} {toIdx : ToIdx M'}
    {c : Set (AbsorbSeg 𝔨 μ N₀ ι₀ toIdx)} (hc : IsChain AbsorbSeg.le c)
    {s₁ s₂ : AbsorbSeg 𝔨 μ N₀ ι₀ toIdx} (hs₁ : s₁ ∈ c) (hs₂ : s₂ ∈ c)
    {i : AIdx M'} (hi₁ : i ∈ s₁.dom) (hi₂ : i ∈ s₂.dom) :
    s₁.Nsub i = s₂.Nsub i ∧ s₁.Mmod i = s₂.Mmod i := by
  rcases eq_or_ne s₁ s₂ with rfl | hne; · exact ⟨rfl, rfl⟩
  rcases hc hs₁ hs₂ hne with ⟨_, hN, hM, _⟩ | ⟨_, hN, hM, _⟩
  exacts [⟨hN i hi₁, hM i hi₁⟩, ⟨(hN i hi₂).symm, (hM i hi₂).symm⟩]
private lemma AbsorbSeg.chainBound {μ : Cardinal.{w}} {toIdx : ToIdx M'}
    (c : Set (AbsorbSeg 𝔨 μ N₀ ι₀ toIdx)) (hc : IsChain AbsorbSeg.le c) (hne : c.Nonempty) :
    ∃ u : AbsorbSeg 𝔨 μ N₀ ι₀ toIdx, ∀ s ∈ c, s.le u := by
  let domU := ⋃ s ∈ c, s.dom; let wit := chainWit AbsorbSeg.dom c hne
  have hwit {i} (hi : i ∈ domU) := chainWit_spec AbsorbSeg.dom hne hi
  have hagree {s} (hs : s ∈ c) {i} (hi : i ∈ s.dom) :
      s.Nsub i = (wit i).Nsub i ∧ s.Mmod i = (wit i).Mmod i :=
    let hU := mem_iUnion₂.mpr ⟨s, hs, hi⟩; AbsorbSeg.chain_agree hc hs (hwit hU).1 hi (hwit hU).2
  let embMU i j (hj : j ∈ domU) (hij : i ≤ j) : (wit i).Mmod i ↪[L] (wit j).Mmod j := eCast
    (hagree (hwit hj).1 ((wit j).isLower hij (hwit hj).2)).2 rfl ((wit j).embM i j (hwit hj).2 hij)
  have hs_emb {s} (hs : s ∈ c) {i j} (hj : j ∈ s.dom) (hij : i ≤ j) :
      eCast (hagree hs (s.isLower hij hj)).2 (hagree hs hj).2 (s.embM i j hj hij) =
        embMU i j (mem_iUnion₂.mpr ⟨s, hs, hj⟩) hij := by
    let hwj := hwit (mem_iUnion₂.mpr ⟨s, hs, hj⟩); dsimp only [embMU]
    rcases eq_or_ne s (wit j) with rfl | hne'
    · rw [Subsingleton.elim (hagree hs hj).2 rfl, Subsingleton.elim
        (hagree hs ((wit j).isLower hij hj)).2 (hagree hwj.1 ((wit j).isLower hij hwj.2)).2]
    · rcases hc hs hwj.1 hne' with ⟨_, _, _, he, _⟩ | ⟨_, _, _, he, _⟩
      · rw [← he hj hij, eCast_trans]
      · rw [← he hwj.2 hij, eCast_trans]
  have hs_iota {s} (hs : s ∈ c) {i} (hi : i ∈ s.dom) (x : s.Nsub i) :
      bCast (hagree hs hi).2 (s.iota i hi x) = (wit i).iota i
        (hwit (mem_iUnion₂.mpr ⟨s, hs, hi⟩)).2 ⟨x.1, (hagree hs hi).1.le x.2⟩ := by
    let hwi := hwit (mem_iUnion₂.mpr ⟨s, hs, hi⟩); rcases eq_or_ne s (wit i) with rfl | hne'
    · rw [Subsingleton.elim (hagree hs hi).2 rfl]; rfl
    · rcases hc hs hwi.1 hne' with ⟨_, _, hM, _, hiota⟩ | ⟨_, _, hM, _, hiota⟩
      · rw [Subsingleton.elim (hagree hs hi).2 (hM i hi)]; exact hiota i hi x
      · have h3 := congrArg (bCast (hagree hs hi).2)
          (hiota i hwi.2 ⟨x.1, (hagree hs hi).1.le x.2⟩).symm
        rw [bCast_trans] at h3
        exact h3.trans (by rw [Subsingleton.elim ((hM i hwi.2).trans (hagree hs hi).2) rfl]; rfl)
  let botI := absorbBot (#M').ord; refine ⟨{
    dom := domU, isLower := chain_isLower AbsorbSeg.dom (fun s ↦ s.isLower) c,
    bot_mem := mem_iUnion₂.mpr ⟨hne.some, hne.some_mem, hne.some.bot_mem⟩,
    Nsub := fun i ↦ (wit i).Nsub i, Nsub_strong := fun i hi ↦ (wit i).Nsub_strong i (hwit hi).2,
    Nsub_mono := fun i j hj hij ↦ (hagree (hwit hj).1 ((wit j).isLower hij (hwit hj).2)).1 ▸
      (wit j).Nsub_mono (hwit hj).2 hij, Mmod := fun i ↦ (wit i).Mmod i,
    Mmod_mem := fun i hi ↦ (wit i).Mmod_mem i (hwit hi).2,
    Mmod_card := fun i hi ↦ (wit i).Mmod_card i (hwit hi).2, embM := embMU,
    embM_strong := fun i j hj hij ↦ (strong_eCast 𝔨 _ _ _).mpr ((wit j).embM_strong i j _ hij),
    embM_refl := fun i hi ↦ by
      dsimp only [embMU]; rw [(wit i).embM_refl i (hwit hi).2,
        Subsingleton.elim (hagree (hwit hi).1 ((wit i).isLower le_rfl (hwit hi).2)).2 rfl]; rfl,
    embM_comp := fun {i j k} hk hij hjk ↦ by
      have hwk := hwit hk; rw [← hs_emb hwk.1 ((wit k).isLower hjk hwk.2) hij]
      dsimp only [embMU]; rw [← eCast_comp, (wit k).embM_comp],
    iota := fun i hi ↦ (wit i).iota i (hwit hi).2, base_Nsub := (wit botI).base_Nsub,
    iota_strong := fun i hi ↦ (wit i).iota_strong i (hwit hi).2,
    iota_comm := fun {i j} hj hij ↦ by
      have hwj := hwit hj; have hiw := (wit j).isLower hij hwj.2; ext x
      let ix : (wit j).Nsub i := ⟨x.1, (hagree hwj.1 hiw).1.ge x.2⟩
      have h1 := DFunLike.congr_fun ((wit j).iota_comm hwj.2 hij) ix
      have h5 := eCast_apply (hagree hwj.1 hiw).2 rfl ((wit j).embM i j hwj.2 hij)
        ((wit j).iota i hiw ix)
      rw [hs_iota hwj.1 hiw ix] at h5; exact h1.trans h5.symm,
    base_Mmod := (wit botI).base_Mmod, base_iota := (wit botI).base_iota,
    absorbed := fun {p q} hq hpq hp ↦ by
      have hwq := hwit hq; obtain ⟨y, hy⟩ := (wit q).absorbed hwq.2 hpq hp; refine ⟨y, ?_⟩
      have h1 := eCast_apply (hagree hwq.1 (wit q).bot_mem).2 rfl ((wit q).embM botI q hwq.2
        (absorbBot_le _ q)) (bCast (wit q).base_Mmod.symm (toIdx p hp))
      rw [bCast_trans] at h1; exact hy.trans h1.symm }, fun s hs ↦ ⟨fun _ hi ↦ mem_iUnion₂.mpr
    ⟨s, hs, hi⟩, fun _ hi ↦ (hagree hs hi).1, fun _ hi ↦ (hagree hs hi).2,
    fun _ _ hj hij ↦ hs_emb hs hj hij, fun _ hi ↦ hs_iota hs hi⟩⟩
private lemma AbsorbSeg.adjoinTop {μ : Cardinal.{w}} {toIdx : ToIdx M'}
    (m : AbsorbSeg 𝔨 μ N₀ ι₀ toIdx) {c : AIdx M'} (hm_dom : m.dom = Iio c)
    (Nc : L.Substructure N) (hNcs : 𝔨.StrongSub Nc)
    (hN_le : ∀ i ∈ m.dom, m.Nsub i ≤ Nc) (Mc : Bundled.{w} L.Structure) (hMcm : 𝔨.Mem Mc)
    (hMcc : #Mc ≤ μ) (emb_c : ∀ i ∈ m.dom, m.Mmod i ↪[L] Mc)
    (hemb_cs : ∀ i (hi : i ∈ m.dom), 𝔨.IsStrongEmb (emb_c i hi))
    (hemb_cc : ∀ ⦃i j⦄ (hi : i ∈ m.dom) (hj : j ∈ m.dom) (hij : i ≤ j),
      (emb_c j hj).comp (m.embM i j hj hij) = emb_c i hi) (iota_c : Nc ↪[L] Mc)
    (hiota_cs : 𝔨.IsStrongEmb iota_c) (hiota_cc : ∀ i (hi : i ∈ m.dom),
      iota_c.comp (Substructure.inclusion (hN_le i hi)) = (emb_c i hi).comp (m.iota i hi))
    (habs_c : ∀ ⦃p⦄, p < c → ∀ (hp : p < absorbTop (#M').ord), ∃ y : Nc, iota_c y =
      emb_c (absorbBot (#M').ord) m.bot_mem (bCast m.base_Mmod.symm (toIdx p hp))) :
    ∃ m' : AbsorbSeg 𝔨 μ N₀ ι₀ toIdx, m.le m' ∧ c ∈ m'.dom := by
  classical
  have hm_lt {x} (hx : x ∈ m.dom) : x < c := mem_Iio.mp (hm_dom ▸ hx)
  let N' i := if i < c then m.Nsub i else Nc; let M's i := if i < c then m.Mmod i else Mc
  have hNl {i} (hi : i ∈ m.dom) : N' i = m.Nsub i := ite_eq_left (hm_lt hi)
  have hMl {i} (hi : i ∈ m.dom) : M's i = m.Mmod i := ite_eq_left (hm_lt hi)
  have hNc : N' c = Nc := ite_eq_right (lt_irrefl c)
  have hMc : M's c = Mc := ite_eq_right (lt_irrefl c)
  have hc_n : c ∉ m.dom := fun h ↦ lt_irrefl c (hm_lt h)
  have hor {x} (hx : x ∈ Iic c) : x ∈ m.dom ∨ x = c :=
    (lt_or_eq_of_le (mem_Iic.mp hx)).imp (fun h ↦ hm_dom ▸ mem_Iio.mpr h) id
  let embM' i j (hj : j ∈ Iic c) (hij : i ≤ j) : M's i ↪[L] M's j :=
    if hj_m : j ∈ m.dom then eCast (hMl (m.isLower hij hj_m)).symm (hMl hj_m).symm
      (m.embM i j hj_m hij) else have hjc : j = c := (hor hj).resolve_left hj_m
      if hi_m : i ∈ m.dom then eCast (hMl hi_m).symm (hjc ▸ hMc).symm (emb_c i hi_m)
      else eCast ((hor (hij.trans hj)).resolve_left hi_m ▸ hMc).symm (hjc ▸ hMc).symm
        (Embedding.refl L Mc)
  let iota' i (hi : i ∈ Iic c) : N' i ↪[L] M's i :=
    if hi_m : i ∈ m.dom then cCast (hMl hi_m).symm ((m.iota i hi_m).comp
      (Substructure.inclusion (hNl hi_m).le)) else have hic : i = c := (hor hi).resolve_left hi_m
      cCast (hic ▸ hMc).symm (iota_c.comp (Substructure.inclusion (hic ▸ hNc).le))
  have hed {i j} (hj : j ∈ m.dom) (hij : i ≤ j) : embM' i j (hm_lt hj).le hij =
      eCast (hMl (m.isLower hij hj)).symm (hMl hj).symm (m.embM i j hj hij) := dite_eq_left hj
  have het {i} (hi : i ∈ m.dom) : embM' i c (mem_Iic.mpr le_rfl) (hm_lt hi).le =
      eCast (hMl hi).symm hMc.symm (emb_c i hi) := by
    dsimp only [embM']; rw [dite_eq_right hc_n, dite_eq_left hi]
  have hecc : embM' c c (mem_Iic.mpr le_rfl) le_rfl =
      eCast hMc.symm hMc.symm (Embedding.refl L Mc) := by
    dsimp only [embM']; rw [dite_eq_right hc_n, dite_eq_right hc_n]
  have hid {i} (hi : i ∈ m.dom) : iota' i (hm_lt hi).le = cCast (hMl hi).symm
      ((m.iota i hi).comp (Substructure.inclusion (hNl hi).le)) := dite_eq_left hi
  have hic : iota' c (mem_Iic.mpr le_rfl) =
      cCast hMc.symm (iota_c.comp (Substructure.inclusion hNc.le)) := dite_eq_right hc_n
  have hmono' : ∀ ⦃i j⦄, j ∈ Iic c → i ≤ j → N' i ≤ N' j := fun i j hj hij ↦ by
    rcases hor hj with hj_m | rfl
    · rw [hNl (m.isLower hij hj_m), hNl hj_m]; exact m.Nsub_mono hj_m hij
    · rcases hor hij with hi_m | rfl; · rw [hNl hi_m, hNc]; exact hN_le i hi_m
      · rfl
  refine ⟨{
    dom := Iic c, isLower := IsLowerSet.Iic c, Nsub := N', Nsub_mono := hmono',
    bot_mem := (hm_lt m.bot_mem).le, Mmod := M's, embM := embM', iota := iota',
    Nsub_strong := fun i hi ↦ (hor hi).elim (fun h ↦ (hNl h).symm ▸ m.Nsub_strong i h)
      (· ▸ hNc.symm ▸ hNcs),
    Mmod_mem := fun i hi ↦ (hor hi).elim (fun h ↦ (hMl h).symm ▸ m.Mmod_mem i h)
      (· ▸ hMc.symm ▸ hMcm),
    Mmod_card := fun i hi ↦ (hor hi).elim (fun h ↦ (hMl h).symm ▸ m.Mmod_card i h)
      (· ▸ hMc.symm ▸ hMcc),
    embM_strong := fun i j hj hij ↦ by
      dsimp only [embM']; split_ifs with hj_m hi_m <;> refine (strong_eCast 𝔨 _ _ _).mpr ?_
      exacts [m.embM_strong i j hj_m hij, hemb_cs i hi_m, 𝔨.isStrongEmb_refl hMcm],
    embM_refl := fun i hi ↦ (hor hi).elim
      (fun hm ↦ by rw [hed hm le_rfl, m.embM_refl i hm]; exact eCast_refl (hMl hm))
      (fun h ↦ by subst h; rw [hecc]; exact eCast_refl hMc),
    embM_comp := fun {i j k} hk hij hjk ↦ by
      rcases hor hk with hk_m | rfl
      · rw [hed hk_m, hed (m.isLower hjk hk_m), hed hk_m, ← eCast_comp, m.embM_comp hk_m hij hjk]
      · rcases hor hjk with hj_m | rfl
        · rw [het hj_m, hed hj_m, het (m.isLower hij hj_m), ← eCast_comp, hemb_cc _ hj_m hij]
        · rcases hor hij with hi_m | rfl; · rw [hecc, het hi_m, ← eCast_comp]; rfl
          · rw [hecc, ← eCast_comp]; rfl,
    iota_strong := fun i hi ↦ by
      rcases hor hi with hi_m | rfl
      · rw [hid hi_m]; exact (strong_cCast 𝔨 _ _).mpr (strong_subCast (hNl hi_m)
          (m.Nsub_strong i hi_m).1 (m.Mmod_mem i hi_m) (m.iota_strong i hi_m))
      · rw [hic]; exact (strong_cCast 𝔨 _ _).mpr (strong_subCast hNc hNcs.1 hMcm hiota_cs),
    iota_comm := fun {i j} hj hij ↦ by
      ext x; dsimp only [Embedding.comp_apply]; rcases hor hj with hj_m | rfl
      · have hi_m := m.isLower hij hj_m; rw [hid hj_m, hid hi_m, hed hj_m, cCast_apply,
          cCast_apply, eCast_apply]; exact congrArg (bCast (hMl hj_m).symm)
            (DFunLike.congr_fun (m.iota_comm hj_m hij) ⟨x.1, (hNl hi_m).le x.2⟩)
      · rcases hor hij with hi_m | rfl
        · rw [hic, hid hi_m, het hi_m, cCast_apply, cCast_apply, eCast_apply]; exact congrArg
            (bCast hMc.symm) (DFunLike.congr_fun (hiota_cc i hi_m) ⟨x.1, (hNl hi_m).le x.2⟩)
        · rw [hic, hecc, cCast_apply, cCast_apply, eCast_apply]; rfl,
    base_Nsub := (hNl m.bot_mem).trans m.base_Nsub, base_Mmod := (hMl m.bot_mem).trans m.base_Mmod,
    base_iota := fun x ↦ by rw [hid m.bot_mem, cCast_apply, bCast_trans]; exact m.base_iota x,
    absorbed := fun {p' q} hq hpq hp' ↦ by
      have hvc := (bCast_trans m.base_Mmod.symm (hMl m.bot_mem).symm (toIdx p' hp')).symm
      rcases hor hq with hq_m | rfl
      · obtain ⟨y, hy⟩ := m.absorbed hq_m hpq hp'; refine ⟨⟨y.1, (hNl hq_m).ge y.2⟩, ?_⟩
        rw [hid hq_m, hed hq_m, cCast_apply, hvc, eCast_apply, ← hy]; rfl
      · obtain ⟨y, hy⟩ := habs_c hpq hp'; refine ⟨⟨y.1, hNc.ge y.2⟩, ?_⟩
        rw [hic, het m.bot_mem, cCast_apply, hvc, eCast_apply, ← hy]; rfl },
    ⟨fun _ hi ↦ (hm_lt hi).le, fun _ hi ↦ (hNl hi).symm, fun _ hi ↦ (hMl hi).symm,
      fun _ _ hj hij ↦ by dsimp only; rw [hed hj hij],
      fun _ hi x ↦ by dsimp only; rw [hid hi, cCast_apply]; rfl⟩, mem_Iic.mpr le_rfl⟩
private lemma AbsorbSeg.extendSucc {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls)
    (hκ : ls < κ) (hSat : IsGaloisSaturated 𝔨 κ N) (hM'lt : #M' < κ) {toIdx : ToIdx M'}
    (m : AbsorbSeg 𝔨 (max #M' ls) N₀ ι₀ toIdx) {c p : AIdx M'} (hm_dom : m.dom = Iio c)
    (hp_dom : p ∈ m.dom) (hp_max : ∀ x ∈ m.dom, x ≤ p) :
    ∃ m' : AbsorbSeg 𝔨 (max #M' ls) N₀ ι₀ toIdx, m.le m' ∧ c ∈ m'.dom := by
  classical
  obtain ⟨hN, hsat⟩ := (isGaloisSaturated_iff _ _ _).mp hSat
  let μ := max #M' ls; have hμ : ℵ₀ ≤ μ := hls.trans (le_max_right _ _)
  have hNpc : #(m.Nsub p) ≤ μ :=
    (mk_le_of_injective (m.iota p hp_dom).injective).trans (m.Mmod_card p hp_dom)
  let x_p := m.embM (absorbBot (#M').ord) p hp_dom (absorbBot_le _ p) (bCast m.base_Mmod.symm
    (toIdx p ((mem_Iio.mp (hm_dom ▸ hp_dom)).trans_le (le_absorbTop _ c))))
  obtain ⟨b, P, strP, hP, g₁, g₂, hg₁, hg₂, hc, ht⟩ := hsat (m.Nsub_strong p hp_dom).mem
    (hNpc.trans_lt (max_lt hM'lt hκ)) (m.Nsub_strong p hp_dom).isStrongEmb
    (GaloisTriple.ofElt (m.Mmod p) (m.Mmod_mem p hp_dom) (m.iota p hp_dom)
      (m.iota_strong p hp_dom) x_p)
  let _ := strP; let g₁' : N ↪[L] P := g₁; let g₂' : m.Mmod p ↪[L] P := g₂
  have hg₁' : 𝔨.IsStrongEmb g₁' := hg₁; have hg₂' : 𝔨.IsStrongEmb g₂' := hg₂
  obtain ⟨Nc, hNcsb, hNcs, hNcc⟩ := hAEC.hasLSNumber N hN (insert b (m.Nsub p : Set N))
  have hNc_le := lsInsertCard hμ (le_max_right _ _) hNpc b hNcc
  obtain ⟨Mcs, hMcsb, hMcs, hMcc⟩ := hAEC.hasLSNumber P hP ((g₁' '' (Nc : Set N)) ∪ range g₂')
  have hMc_le : #Mcs ≤ μ := hMcc.trans <| max_le ((mk_union_le _ _).trans <| (add_le_add
    (mk_image_le.trans hNc_le) (mk_range_le.trans (m.Mmod_card p hp_dom))).trans
    (add_eq_self hμ).le) (le_max_right _ _)
  let Mc : Bundled.{w} L.Structure := Bundled.of (↥Mcs)
  let h₂ : ∀ z, g₂' z ∈ Mcs := fun z ↦ hMcsb (Or.inr ⟨z, rfl⟩)
  let h₁ : ∀ z : Nc, (g₁'.comp Nc.subtype) z ∈ Mcs := fun z ↦ hMcsb (Or.inl ⟨z.1, z.2, rfl⟩)
  let emb_pc : m.Mmod p ↪[L] Mc := Embedding.codRestrict Mcs g₂' h₂
  have hemb_pc := HasCoherence.isStrongEmb_of_comp hAEC.hasCoherence (m.Mmod_mem p hp_dom) hMcs.mem
    hP ((Embedding.subtype_comp_codRestrict g₂' Mcs h₂).symm ▸ hg₂') hMcs.isStrongEmb
  let iota_c : Nc ↪[L] Mc := Embedding.codRestrict Mcs (g₁'.comp Nc.subtype) h₁
  have hiota_c := HasCoherence.isStrongEmb_of_comp hAEC.hasCoherence hNcs.mem hMcs.mem hP
    ((Embedding.subtype_comp_codRestrict (g₁'.comp Nc.subtype) Mcs h₁).symm ▸
      𝔨.isStrongEmb_comp hNcs.mem hN hP hNcs.isStrongEmb hg₁') hMcs.isStrongEmb
  have hNp_le : m.Nsub p ≤ Nc := fun z hz ↦ hNcsb (mem_insert_of_mem b hz)
  refine m.adjoinTop hm_dom Nc hNcs (fun i hi ↦ (m.Nsub_mono hp_dom (hp_max i hi)).trans hNp_le) Mc
    hMcs.mem hMc_le (fun i hi ↦ emb_pc.comp (m.embM i p hp_dom (hp_max i hi)))
    (fun i hi ↦ 𝔨.isStrongEmb_comp (m.Mmod_mem i hi) (m.Mmod_mem p hp_dom) hMcs.mem
      (m.embM_strong i p hp_dom (hp_max i hi)) hemb_pc)
    (fun i j _ hj hij ↦ by rw [Embedding.comp_assoc, m.embM_comp hp_dom hij (hp_max j hj)])
    iota_c hiota_c (fun i hi ↦ by
      ext x; apply Subtype.ext; have h1 := DFunLike.congr_fun (m.iota_comm hp_dom (hp_max i hi)) x
      dsimp only [Embedding.comp_apply] at h1 ⊢
      change g₁' x.1 = g₂' ((m.embM i p hp_dom (hp_max i hi)) (m.iota i hi x))
      rw [← h1]; exact DFunLike.congr_fun hc ⟨x.1, m.Nsub_mono hp_dom (hp_max i hi) x.2⟩)
    fun {p'} hp'c hp'top ↦ by
      rcases lt_or_eq_of_le (hp_max p' (hm_dom.symm ▸ mem_Iio.mpr hp'c)) with hlt | rfl
      · obtain ⟨y, hy⟩ := m.absorbed hp_dom hlt hp'top; refine ⟨⟨y.1, hNp_le y.2⟩, Subtype.ext ?_⟩
        change g₁' y.1 = g₂' ((m.embM (absorbBot (#M').ord) p hp_dom _) _)
        rw [← hy]; exact DFunLike.congr_fun hc y
      · exact ⟨⟨b, hNcsb (mem_insert b _)⟩, Subtype.ext (congrFun ht ())⟩
private lemma AbsorbSeg.extendLimit {ls : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls)
    (hN : 𝔨.Mem N) {toIdx : ToIdx M'} (m : AbsorbSeg 𝔨 (max #M' ls) N₀ ι₀ toIdx) {c : AIdx M'}
    (hm_dom : m.dom = Iio c) (hnomax : ¬ ∃ p ∈ m.dom, ∀ x ∈ m.dom, x ≤ p) :
    ∃ m' : AbsorbSeg 𝔨 (max #M' ls) N₀ ι₀ toIdx, m.le m' ∧ c ∈ m'.dom := by
  classical
  let μ := max #M' ls; have hμ : ℵ₀ ≤ μ := hls.trans (le_max_right _ _)
  let ι : Type w := ↥m.dom; have : Nonempty ι := ⟨⟨absorbBot (#M').ord, m.bot_mem⟩⟩
  have hι : #ι ≤ μ := (mk_set_le m.dom).trans (card_absorbIdx_le hls)
  let N_ord : ι →o L.Substructure N := ⟨fun i ↦ m.Nsub i.1, fun _ j h ↦ m.Nsub_mono j.2 h⟩
  let Nc := ⨆ i : ι, N_ord i
  have hNcs := hAEC.hasChainUnion.2 N_ord.monotone hN fun i ↦ m.Nsub_strong i.1 i.2
  let G (i : ι) : Type w := m.Mmod i.1; let sys (i j : ι) (h : i ≤ j) := m.embM i.1 j.1 j.2 h
  have : DirectedSystem G (fun i j h ↦ ⇑(sys i j h)) :=
    { map_self := fun i x ↦ by dsimp [sys]; rw [m.embM_refl i.1 i.2]; rfl,
      map_map := fun {i j k} hij hjk x ↦ by dsimp [sys]; rw [← m.embM_comp i.2 hij hjk]; rfl }
  obtain ⟨hMcm, hof_str⟩ := IsAEC.hasDirectLimit hAEC
    (fun i : ι ↦ m.Mmod_mem i.1 i.2) (fun i j h ↦ m.embM_strong i.1 j.1 j.2 h)
  let Mc : Bundled.{w} L.Structure := ⟨Language.DirectLimit G sys, inferInstance⟩
  let ofDL := Language.DirectLimit.of L ι G sys
  have hMc_le : #Mc ≤ μ := (mk_le_of_surjective (f := fun p : Σ i : ι, G i ↦ ofDL p.1 p.2)
    fun z ↦ let ⟨i, x, hx⟩ := Language.DirectLimit.exists_of z; ⟨⟨i, x⟩, hx⟩).trans <| by
      rw [mk_sigma]; exact card_sum_le_of_le hμ hι fun i ↦ m.Mmod_card i.1 i.2
  let g_N (i : ι) : N_ord i ↪[L] Mc := (ofDL i).comp (m.iota i.1 i.2)
  have hg_N : ∀ i j hij x, g_N j (Substructure.inclusion (N_ord.monotone hij) x) = g_N i x := by
    intro i j hij x; have hmc := DFunLike.congr_fun (m.iota_comm j.2 hij) x
    dsimp only [Embedding.comp_apply] at hmc
    change (ofDL j) ((m.iota j.1 j.2) (Substructure.inclusion (m.Nsub_mono j.2 hij) x)) = _
    rw [hmc]; exact Language.DirectLimit.of_f (L := L) (G := G) (f := sys)
  obtain ⟨iota_c, hiota_c, hiota_c_comm⟩ := iSup_strongEmb_of_compatible hAEC hN hMcm N_ord
    (fun i ↦ m.Nsub_strong i.1 i.2) g_N (fun i ↦ 𝔨.isStrongEmb_comp (m.Nsub_strong i.1 i.2).mem
      (m.Mmod_mem i.1 i.2) hMcm (m.iota_strong i.1 i.2) (hof_str i)) hg_N
  refine m.adjoinTop hm_dom Nc hNcs (fun i hi ↦ le_iSup N_ord ⟨i, hi⟩) Mc hMcm hMc_le
    (fun i hi ↦ ofDL ⟨i, hi⟩) (fun i hi ↦ hof_str ⟨i, hi⟩) (fun i j hi hj hij ↦ by
      ext x; dsimp only [Embedding.comp_apply]; exact Language.DirectLimit.of_f (L := L)
        (G := G) (f := sys) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (hij := hij) (x := x))
    iota_c hiota_c (fun i hi ↦ hiota_c_comm ⟨i, hi⟩) fun {p'} hp'c hp'top ↦ by
      obtain ⟨q', hq'_m, hp'q'⟩ : ∃ q' ∈ m.dom, p' < q' := by
        by_contra hn; push Not at hn; exact hnomax ⟨p', hm_dom ▸ mem_Iio.mpr hp'c, hn⟩
      obtain ⟨y, hy⟩ := m.absorbed hq'_m hp'q' hp'top
      refine ⟨⟨y.1, le_iSup N_ord ⟨q', hq'_m⟩ y.2⟩, ?_⟩
      have hL : (iota_c : Nc ↪[L] Mc) ⟨y.1, le_iSup N_ord ⟨q', hq'_m⟩ y.2⟩ =
          ofDL ⟨q', hq'_m⟩ (m.iota q' hq'_m y) := by
        change iota_c (Substructure.inclusion (le_iSup N_ord ⟨q', hq'_m⟩) y) = _
        rw [← Embedding.comp_apply iota_c, hiota_c_comm ⟨q', hq'_m⟩]; rfl
      rw [hL, hy]; exact Language.DirectLimit.of_f (L := L) (G := G) (f := sys)
        (i := ⟨absorbBot (#M').ord, m.bot_mem⟩) (j := ⟨q', hq'_m⟩) (hij := absorbBot_le _ q')
        (x := bCast m.base_Mmod.symm (toIdx p' hp'top))
end AbsorbSegSection
private structure RoundState {L : Language.{u, v}} (𝔨 : StructureClass.{u, v, w} L)
    (N : Type w) [L.Structure N] (μ : Cardinal.{w}) where
  Nsub : L.Substructure N
  Mmod : Bundled.{w} L.Structure
  iota : Nsub ↪[L] Mmod
  N_strong : 𝔨.StrongSub Nsub
  M_mem : 𝔨.Mem Mmod
  M_card : #Mmod ≤ μ
  iota_strong : 𝔨.IsStrongEmb iota
private noncomputable def RoundState.next {𝔨 : StructureClass.{u, v, w} L}
    {ls κ μ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hμ : μ < κ) (hlsμ : ls ≤ μ) {N : Type w} [L.Structure N]
    (hSat : IsGaloisSaturated 𝔨 κ N) (s : RoundState 𝔨 N μ) :
    {t : RoundState 𝔨 N μ // ∃ (hNN : s.Nsub ≤ t.Nsub) (f : s.Mmod ↪[L] t.Mmod),
      𝔨.IsStrongEmb f ∧ t.iota.comp (Substructure.inclusion hNN) = f.comp s.iota ∧
        ∀ x : s.Mmod, ∃ y : t.Nsub, t.iota y = f x} :=
  Classical.indefiniteDescription _ <| by
    have hN : 𝔨.Mem N := hSat.mem; let θ := (#s.Mmod).ord
    obtain ⟨eM'⟩ := Cardinal.eq.mp (mk_ord_toType #s.Mmod)
    let mk₁ := Ordinal.ToType.mk (o := θ + 1); let mk₀ := Ordinal.ToType.mk (o := θ)
    let toIdx (p : (θ + 1).ToType) (hp : p < absorbTop θ) : s.Mmod :=
      eM' (mk₀ ⟨(mk₁.symm p).1, (absorb_lt_top_iff θ p).mp hp⟩)
    have htoIdx : ∀ x : s.Mmod, ∃ p, ∃ hp : p < absorbTop θ, toIdx p hp = x := fun x ↦ by
      let k := eM'.symm x; have hk := (mk₀.symm k).2; let p : (θ + 1).ToType :=
        mk₁ ⟨(mk₀.symm k).1, hk.trans (Order.succ_eq_add_one θ ▸ Order.lt_succ θ)⟩
      have hv : (mk₁.symm p).1 = (mk₀.symm k).1 :=
        congrArg Subtype.val (OrderIso.symm_apply_apply mk₁ _)
      have hp : p < absorbTop θ := (absorb_lt_top_iff θ p).mpr (hv ▸ hk); refine ⟨p, hp, ?_⟩
      change eM' (mk₀ ⟨_, _⟩) = x; rw [show mk₀ ⟨(mk₁.symm p).1, (absorb_lt_top_iff θ p).mp hp⟩ =
        k from (by rw [← mk₀.apply_symm_apply k]; congr 1; ext; exact hv), eM'.apply_symm_apply]
    have : Nonempty (AbsorbSeg 𝔨 (max #s.Mmod ls) s.Nsub s.iota toIdx) := ⟨{
      dom := {absorbBot θ}, bot_mem := mem_singleton _, Nsub := fun _ ↦ s.Nsub,
      isLower := fun _ j hij hj ↦ mem_singleton_iff.mpr
        (le_antisymm (hij.trans (mem_singleton_iff.mp hj).le) (absorbBot_le θ j)),
      Nsub_strong := fun _ _ ↦ s.N_strong, Nsub_mono := fun _ _ _ _ ↦ le_rfl,
      Mmod := fun _ ↦ s.Mmod, Mmod_mem := fun _ _ ↦ s.M_mem, Mmod_card := fun _ _ ↦ le_max_left _ _,
      embM := fun _ _ _ _ ↦ Embedding.refl L s.Mmod, embM_refl := fun _ _ ↦ rfl,
      embM_strong := fun _ _ _ _ ↦ 𝔨.isStrongEmb_refl s.M_mem, embM_comp := fun {_ _ _} _ _ _ ↦ rfl,
      iota := fun _ _ ↦ s.iota, iota_strong := fun _ _ ↦ s.iota_strong,
      iota_comm := fun {_ _} _ _ ↦ rfl, base_Nsub := rfl, base_Mmod := rfl,
      base_iota := fun _ ↦ rfl, absorbed := fun {p q} hq hpq _ ↦
        absurd ((mem_singleton_iff.mp hq ▸ hpq).not_ge (absorbBot_le θ p)) not_false }⟩
    obtain ⟨m, hm_max⟩ := exists_maximal_of_nonempty_chains_bounded (r := AbsorbSeg.le (𝔨 := 𝔨)
      (μ := max #s.Mmod ls) (N₀ := s.Nsub) (ι₀ := s.iota) (toIdx := toIdx))
      AbsorbSeg.chainBound fun h₁₂ h₂₃ ↦ AbsorbSeg.le_trans h₁₂ h₂₃
    have hm_univ : m.dom = Set.univ := lower_eq_univ_of_maximal AbsorbSeg.dom AbsorbSeg.isLower
      (fun _ _ h ↦ h.choose) hm_max fun a c ha ↦ by
        by_cases hmax : ∃ p ∈ a.dom, ∀ x ∈ a.dom, x ≤ p
        · exact AbsorbSeg.extendSucc hAEC hls hκ hSat (s.M_card.trans_lt hμ) a ha
            hmax.choose_spec.1 hmax.choose_spec.2
        · exact AbsorbSeg.extendLimit hAEC hls hN a ha hmax
    have ht : absorbTop θ ∈ m.dom := hm_univ ▸ mem_univ _
    have hbl := absorbBot_le θ (absorbTop θ)
    have hNN : s.Nsub ≤ m.Nsub (absorbTop θ) := m.base_Nsub.symm.le.trans (m.Nsub_mono ht hbl)
    refine ⟨⟨m.Nsub (absorbTop θ), m.Mmod (absorbTop θ), m.iota (absorbTop θ) ht,
        m.Nsub_strong _ ht, m.Mmod_mem _ ht, (m.Mmod_card _ ht).trans (max_le s.M_card hlsμ),
        m.iota_strong _ ht⟩, hNN, (m.embM (absorbBot θ) (absorbTop θ) ht hbl).comp
        (cCast m.base_Mmod.symm (Embedding.refl L s.Mmod)),
      𝔨.isStrongEmb_comp s.M_mem (m.Mmod_mem _ m.bot_mem) (m.Mmod_mem _ ht) ((strong_cCast 𝔨
        m.base_Mmod.symm (Embedding.refl L s.Mmod)).mpr (𝔨.isStrongEmb_refl s.M_mem))
        (m.embM_strong _ _ ht hbl), ?_, fun x ↦ ?_⟩
    · ext x; have hcast : bCast m.base_Mmod.symm (s.iota x) = m.iota (absorbBot θ) m.bot_mem
          (Substructure.inclusion m.base_Nsub.ge x) := by rw [← m.base_iota x, bCast_trans]; rfl
      change (m.iota (absorbTop θ) ht) (Substructure.inclusion hNN x) = (m.embM (absorbBot θ)
        (absorbTop θ) ht hbl) ((cCast m.base_Mmod.symm (Embedding.refl L s.Mmod)) (s.iota x))
      rw [cCast_apply, Embedding.refl_apply, hcast]
      exact DFunLike.congr_fun (m.iota_comm ht hbl) (Substructure.inclusion m.base_Nsub.ge x)
    · obtain ⟨p, hp, rfl⟩ := htoIdx x; obtain ⟨y, hy⟩ := m.absorbed ht hp hp
      exact ⟨y, hy.trans (congrArg _ (by rw [cCast_apply, Embedding.refl_apply]))⟩

/-- **Galois saturation implies model homogeneity**: in any AEC with $\kappa > \mathrm{ls} \ge
\aleph_0$, every $\kappa$-Galois saturated model is $\kappa$-model homogeneous (even for singular
$\kappa$). -/
theorem IsGaloisSaturated.isModelHomogeneous {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    {N : Type w} [L.Structure N] (hSat : IsGaloisSaturated 𝔨 κ N) :
    IsModelHomogeneous 𝔨 κ N := by
  classical
  have hN : 𝔨.Mem N := hSat.mem; refine (isModelHomogeneous_iff _ _ _).mpr ⟨hN,
    fun {M₀ M'} _ instM' hM₀ hM' hM'lt {f₀ h₀} hf₀ hh₀ ↦ ?_⟩
  let μ := max #M' ls; let N₀ := h₀.toHom.range
  have hN₀s := (𝔨.isStrongEmb_iff_strongSub_range hM₀ hN h₀).mp hh₀
  let ι₀ : N₀ ↪[L] M' := f₀.comp h₀.equivRange.symm.toEmbedding
  let seq : ℕ → RoundState 𝔨 N μ := Nat.rec ⟨N₀, ⟨M', instM'⟩, ι₀, hN₀s, hM', le_max_left _ _,
    𝔨.isStrongEmb_comp hN₀s.mem hM₀ hM' (𝔨.isStrongEmb_equiv hN₀s.mem h₀.equivRange.symm) hf₀⟩
    fun _ s ↦ (RoundState.next hAEC hls hκ (max_lt hM'lt hκ) (le_max_right _ _) hSat s).1
  let nextS n := RoundState.next hAEC hls hκ (max_lt hM'lt hκ) (le_max_right _ _) hSat (seq n)
  have hN_mono : Monotone fun n ↦ (seq n).Nsub :=
    monotone_nat_of_le_succ fun n ↦ (nextS n).2.choose
  let f_succ n : (seq n).Mmod ↪[L] (seq (n + 1)).Mmod := (nextS n).2.choose_spec.choose
  let G (n : ULift.{w} ℕ) : Type w := (seq n.down).Mmod
  let f_sys (i j : ULift.{w} ℕ) (hij : i ≤ j) := DirectedSystem.natLERec f_succ i.down j.down hij
  have : DirectedSystem G fun i j h ↦ ⇑(f_sys i j h) :=
    { map_self := fun i x ↦ by simp [f_sys, DirectedSystem.coe_natLERec, Nat.leRecOn_self],
      map_map := fun {i j k} hij hjk x ↦ DirectedSystem.map_map
        (f := fun a b h ↦ ⇑(DirectedSystem.natLERec f_succ a b h)) hij hjk x }
  have hf_sys_str : ∀ i j (h : i ≤ j), 𝔨.IsStrongEmb (f_sys i j h) := fun ⟨a⟩ ⟨b⟩ hab ↦ by
    change a ≤ b at hab; induction hab with
    | refl => exact (by ext; simp [f_sys, DirectedSystem.coe_natLERec, Nat.leRecOn_self] :
        f_sys ⟨a⟩ ⟨a⟩ le_rfl = Embedding.refl L _) ▸ 𝔨.isStrongEmb_refl (seq a).M_mem
    | @step b' h ih =>
      have hstep : f_sys ⟨a⟩ ⟨b' + 1⟩ (Nat.le_succ_of_le h) =
          (f_succ b').comp (f_sys ⟨a⟩ ⟨b'⟩ h) := by
        ext; simp [f_sys, DirectedSystem.coe_natLERec, Nat.leRecOn_succ h]
      rw [hstep]
      exact 𝔨.isStrongEmb_comp (seq a).M_mem (seq b').M_mem (seq (b' + 1)).M_mem ih
        (nextS b').2.choose_spec.choose_spec.1
  obtain ⟨hDL_mem, hDL_of⟩ := IsAEC.hasDirectLimit hAEC
    (fun i : ULift.{w} ℕ ↦ (seq i.down).M_mem) hf_sys_str
  let ofDL := Language.DirectLimit.of L (ULift.{w} ℕ) G f_sys
  let N_ord : ULift.{w} ℕ →o L.Substructure N := ⟨fun i ↦ (seq i.down).Nsub, fun _ _ h ↦ hN_mono h⟩
  let N_inf := ⨆ i : ULift.{w} ℕ, N_ord i
  let g_N (i : ULift.{w} ℕ) : N_ord i ↪[L] Language.DirectLimit G f_sys :=
    (ofDL i).comp (seq i.down).iota
  have hf1_eq (n : ℕ) : f_sys ⟨n⟩ ⟨n + 1⟩ (Nat.le_succ n) = f_succ n := by
    ext w; simp [f_sys, DirectedSystem.coe_natLERec, Nat.leRecOn_succ le_rfl, Nat.leRecOn_self]
  have hg_N : ∀ i j hij x,
      g_N j (Substructure.inclusion (N_ord.monotone hij) x) = g_N i x := by
    rintro ⟨a⟩ ⟨b⟩ hab x; change a ≤ b at hab; induction hab with
    | refl => rfl
    | @step b' h ih =>
      have hs := DFunLike.congr_fun (nextS b').2.choose_spec.choose_spec.2.1
        (Substructure.inclusion (hN_mono h) x); dsimp only [Embedding.comp_apply] at hs
      change ofDL ⟨b' + 1⟩ ((nextS b').1.iota (Substructure.inclusion
        (nextS b').2.choose (Substructure.inclusion (hN_mono h) x))) = _
      rw [hs]; change ofDL ⟨b' + 1⟩ (f_succ b' _) = _
      rw [← hf1_eq b', Language.DirectLimit.of_f]; exact ih
  obtain ⟨lift_ι, _, hlift_comm⟩ := iSup_strongEmb_of_compatible hAEC hN hDL_mem N_ord
    (fun i ↦ (seq i.down).N_strong) g_N (fun i ↦ 𝔨.isStrongEmb_comp (seq i.down).N_strong.mem
      (seq i.down).M_mem hDL_mem (seq i.down).iota_strong (hDL_of i)) hg_N
  have hlift_surj : Function.Surjective lift_ι := fun z ↦ by
    obtain ⟨⟨n⟩, x, rfl⟩ := Language.DirectLimit.exists_of z
    obtain ⟨y, hy⟩ := (nextS n).2.choose_spec.choose_spec.2.2 x
    refine ⟨Substructure.inclusion (le_iSup N_ord ⟨n + 1⟩) y, ?_⟩
    rw [← Embedding.comp_apply lift_ι, hlift_comm ⟨n + 1⟩]
    change ofDL ⟨n + 1⟩ ((seq (n + 1)).iota y) = _; rw [hy]
    change ofDL ⟨n + 1⟩ (f_succ n x) = _; rw [← hf1_eq n]; exact Language.DirectLimit.of_f
  let e_iso : N_inf ≃[L] Language.DirectLimit G f_sys :=
    ⟨Equiv.ofBijective lift_ι ⟨lift_ι.injective, hlift_surj⟩, lift_ι.map_fun', lift_ι.map_rel'⟩
  have hNinf := hAEC.hasChainUnion.2 N_ord.monotone hN fun i ↦ (seq i.down).N_strong
  refine ⟨(N_inf.subtype.comp e_iso.symm.toEmbedding).comp (ofDL ⟨0⟩), 𝔨.isStrongEmb_comp hM'
    hDL_mem hN (hDL_of ⟨0⟩) (𝔨.isStrongEmb_comp hDL_mem hNinf.mem hN
      (𝔨.isStrongEmb_equiv hDL_mem e_iso.symm) hNinf.isStrongEmb), ?_⟩
  ext x; have h1 : e_iso (Substructure.inclusion (le_iSup N_ord ⟨0⟩) (h₀.equivRange x)) =
      ofDL ⟨0⟩ (f₀ x) := by
    change lift_ι (Substructure.inclusion _ (h₀.equivRange x)) = _
    rw [← Embedding.comp_apply lift_ι, hlift_comm ⟨0⟩]; change ofDL ⟨0⟩
      (f₀ (h₀.equivRange.symm (h₀.equivRange x))) = _; rw [h₀.equivRange.symm_apply_apply]
  change N_inf.subtype (e_iso.symm (ofDL ⟨0⟩ (f₀ x))) = h₀ x; rw [← h1]
  exact (congrArg N_inf.subtype (e_iso.symm_apply_apply _)).trans (Embedding.equivRange_apply h₀ x)

/-- **Characterization of Galois saturation as model homogeneity**: in any AEC with
amalgamation and $\kappa > \mathrm{ls} \ge \aleph_0$, $\kappa$-Galois saturation is equivalent to
$\kappa$-model homogeneity. -/
theorem isGaloisSaturated_iff_isModelHomogeneous {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hAP : HasAmalgamation 𝔨) (N : Type w) [L.Structure N] :
    IsGaloisSaturated 𝔨 κ N ↔ IsModelHomogeneous 𝔨 κ N :=
  ⟨fun h ↦ h.isModelHomogeneous hAEC hls hκ, fun h ↦ h.isGaloisSaturated hAEC hls hκ hAP⟩

end Equivalence

/-! ### 4. Universality and Uniqueness of Saturated and Homogeneous Models -/

section UniversalityAndUniqueness

variable {L : Language.{u, v}}

private lemma card_Iic_ord_lt {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (c : κ.ord.ToType) : #(Iic c) < κ :=
  have hmk : #κ.ord.ToType = κ := mk_ord_toType κ
  (mk_Iic_lt c (by rw [hmk, Ordinal.type_toType]) (by rw [hmk]; exact hκ)).trans_eq hmk
private lemma IsModelHomogeneous.embed_of_card_lt {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hJEP : HasJointEmbedding 𝔨) {M N : Type w} [L.Structure M] [L.Structure N]
    (hM : 𝔨.Mem M) (hMlt : #M < κ) (hHom : IsModelHomogeneous 𝔨 κ N) :
    ∃ f : M ↪[L] N, 𝔨.IsStrongEmb f := by
  obtain ⟨hN, hhom⟩ := (isModelHomogeneous_iff _ _ _).mp hHom
  obtain ⟨B₀, _, hB₀s, hB₀c⟩ := hAEC.hasLSNumber N hN ∅
  obtain ⟨P, strP, hP, g₁, g₂, hg₁, hg₂⟩ := hJEP hM hN
  let _ := strP; let A : Set P := range g₁ ∪ range (g₂.comp B₀.subtype)
  have hB₀lt : #B₀ < κ :=
    hB₀c.trans_lt <| max_lt (by simpa using (aleph0_pos.trans_le hls).trans hκ) hκ
  have hAlt : #A < κ := (mk_union_le _ _).trans_lt <| add_lt_of_lt (hls.trans hκ.le)
    (mk_range_le.trans_lt hMlt) (mk_range_le.trans_lt hB₀lt)
  obtain ⟨M', hAM', hM's, hM'c⟩ := hAEC.hasLSNumber P hP A
  have hB₀_le : (g₂.comp B₀.subtype).toHom.range ≤ M' := fun _ ⟨x, hx⟩ ↦ hAM' (Or.inr ⟨x, hx⟩)
  have hB₀R := (𝔨.isStrongEmb_iff_strongSub_range hB₀s.mem hP _).mp
    (𝔨.isStrongEmb_comp hB₀s.mem hN hP hB₀s.isStrongEmb hg₂)
  obtain ⟨k, hk, _⟩ := hhom hB₀s.mem hM's.mem (hM'c.trans_lt (max_lt hAlt hκ))
    (𝔨.isStrongEmb_comp hB₀s.mem hB₀R.mem hM's.mem (𝔨.isStrongEmb_equiv hB₀s.mem
      (g₂.comp B₀.subtype).equivRange) (hAEC.hasCoherence hP hB₀_le hB₀R hM's)) hB₀s.isStrongEmb
  have hM_le : g₁.toHom.range ≤ M' := fun _ ⟨x, hx⟩ ↦ hAM' (Or.inl ⟨x, hx⟩)
  have hfMR := (𝔨.isStrongEmb_iff_strongSub_range hM hP g₁).mp hg₁
  exact ⟨k.comp ((Substructure.inclusion hM_le).comp g₁.equivRange.toEmbedding),
    𝔨.isStrongEmb_comp hM hM's.mem hN (𝔨.isStrongEmb_comp hM hfMR.mem hM's.mem
      (𝔨.isStrongEmb_equiv hM g₁.equivRange) (hAEC.hasCoherence hP hM_le hfMR hM's)) hk⟩
private structure OrdEmbSeg (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w})
    {M N : Type w} [L.Structure M] [L.Structure N] {κ : Cardinal.{w}}
    (eM : κ.ord.ToType ≃ M) (target : κ.ord.ToType → Set N) where
  dom : Set κ.ord.ToType
  isLower : IsLowerSet dom
  SM : κ.ord.ToType → L.Substructure M
  SM_strong : ∀ i ∈ dom, 𝔨.StrongSub (SM i)
  SM_card : ∀ i ∈ dom, #(SM i) ≤ max ls #(Iic i)
  SM_mono : ∀ ⦃i j⦄, j ∈ dom → i ≤ j → SM i ≤ SM j
  covM : ∀ i ∈ dom, eM i ∈ SM i
  emb : ∀ i, i ∈ dom → SM i ↪[L] N
  emb_strong : ∀ i (hi : i ∈ dom), 𝔨.IsStrongEmb (emb i hi)
  emb_comm : ∀ ⦃i j⦄ (hj : j ∈ dom) (hij : i ≤ j) (x : SM i),
    emb j hj ⟨x.1, SM_mono hj hij x.2⟩ = emb i (isLower hij hj) x
  covN : ∀ i (hi : i ∈ dom), target i ⊆ range (emb i hi)
section OrdEmbSegSection
variable {M N : Type w} [L.Structure M] [L.Structure N] {κ ls : Cardinal.{w}}
  {𝔨 : StructureClass.{u, v, w} L} {eM : κ.ord.ToType ≃ M} {target : κ.ord.ToType → Set N}
private def OrdEmbSeg.le (s₁ s₂ : OrdEmbSeg 𝔨 ls eM target) : Prop :=
  ∃ (hdom : s₁.dom ⊆ s₂.dom) (hS : ∀ i ∈ s₁.dom, s₁.SM i = s₂.SM i),
    ∀ i (hi : i ∈ s₁.dom) (x : s₁.SM i), s₁.emb i hi x = s₂.emb i (hdom hi) ⟨x.1, (hS i hi).le x.2⟩
private lemma OrdEmbSeg.le_trans {s₁ s₂ s₃ : OrdEmbSeg 𝔨 ls eM target}
    (h₁₂ : s₁.le s₂) (h₂₃ : s₂.le s₃) : s₁.le s₃ :=
  let ⟨hd₁₂, hS₁₂, he₁₂⟩ := h₁₂; let ⟨hd₂₃, hS₂₃, he₂₃⟩ := h₂₃
  ⟨hd₁₂.trans hd₂₃, fun i hi ↦ (hS₁₂ i hi).trans (hS₂₃ i (hd₁₂ hi)),
    fun i hi x ↦ (he₁₂ i hi x).trans (he₂₃ i (hd₁₂ hi) ⟨x.1, (hS₁₂ i hi).le x.2⟩)⟩
private lemma OrdEmbSeg.chain_agree {c : Set (OrdEmbSeg 𝔨 ls eM target)}
    (hc : IsChain OrdEmbSeg.le c) {s₁ s₂ : OrdEmbSeg 𝔨 ls eM target} (hs₁ : s₁ ∈ c)
    (hs₂ : s₂ ∈ c) {i : κ.ord.ToType} (hi₁ : i ∈ s₁.dom) (hi₂ : i ∈ s₂.dom) :
    s₁.SM i = s₂.SM i := by
  rcases eq_or_ne s₁ s₂ with rfl | hne; · rfl
  rcases hc hs₁ hs₂ hne with ⟨_, hS, _⟩ | ⟨_, hS, _⟩; exacts [hS i hi₁, (hS i hi₂).symm]
private lemma OrdEmbSeg.chainBound (c : Set (OrdEmbSeg 𝔨 ls eM target))
    (hc : IsChain OrdEmbSeg.le c) (hne : c.Nonempty) :
    ∃ u : OrdEmbSeg 𝔨 ls eM target, ∀ s ∈ c, s.le u := by
  let domU := ⋃ s ∈ c, s.dom; let wit := chainWit OrdEmbSeg.dom c hne
  have hwit {i} (hi : i ∈ domU) := chainWit_spec OrdEmbSeg.dom hne hi
  have hagree {s} (hs : s ∈ c) {i} (hi : i ∈ s.dom) : s.SM i = (wit i).SM i :=
    let hiU := mem_iUnion₂.mpr ⟨s, hs, hi⟩; OrdEmbSeg.chain_agree hc hs (hwit hiU).1 hi (hwit hiU).2
  have hs_emb {s} (hs : s ∈ c) {i} (hi : i ∈ s.dom) (x : s.SM i) : s.emb i hi x =
      (wit i).emb i (hwit (mem_iUnion₂.mpr ⟨s, hs, hi⟩)).2 ⟨x.1, (hagree hs hi).le x.2⟩ := by
    let hwi := hwit (mem_iUnion₂.mpr ⟨s, hs, hi⟩); rcases eq_or_ne s (wit i) with rfl | hne'; · rfl
    rcases hc hs hwi.1 hne' with ⟨_, _, he⟩ | ⟨_, _, he⟩
    exacts [he i hi x, (he i hwi.2 ⟨x.1, (hagree hs hi).le x.2⟩).symm]
  refine ⟨{
    dom := domU, isLower := chain_isLower OrdEmbSeg.dom (fun s ↦ s.isLower) c,
    SM := fun i ↦ (wit i).SM i, SM_strong := fun i hi ↦ (wit i).SM_strong i (hwit hi).2,
    SM_card := fun i hi ↦ (wit i).SM_card i (hwit hi).2,
    SM_mono := fun i j hj hij ↦ (hagree (hwit hj).1 ((wit j).isLower hij (hwit hj).2)) ▸
      (wit j).SM_mono (hwit hj).2 hij,
    covM := fun i hi ↦ (wit i).covM i (hwit hi).2, emb := fun i hi ↦ (wit i).emb i (hwit hi).2,
    emb_strong := fun i hi ↦ (wit i).emb_strong i (hwit hi).2,
    covN := fun i hi ↦ (wit i).covN i (hwit hi).2,
    emb_comm := fun {i j} hj hij x ↦ let hwi := (wit j).isLower hij (hwit hj).2
      let y : (wit j).SM i := ⟨x.1, (hagree (hwit hj).1 hwi).ge x.2⟩
      ((wit j).emb_comm (hwit hj).2 hij y).trans (hs_emb (hwit hj).1 hwi y) }, fun s hs ↦
    ⟨fun _ hi ↦ mem_iUnion₂.mpr ⟨s, hs, hi⟩, fun _ hi ↦ hagree hs hi, fun _ hi ↦ hs_emb hs hi⟩⟩
end OrdEmbSegSection
private lemma OrdEmbSeg.extend {𝔨 : StructureClass.{u, v, w} L} {ls κ : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ) (hJEP : HasJointEmbedding 𝔨)
    {M N : Type w} [L.Structure M] [L.Structure N] (hM : 𝔨.Mem M) (hN : 𝔨.Mem N)
    (hHomN : IsModelHomogeneous 𝔨 κ N) {eM : κ.ord.ToType ≃ M} {target : κ.ord.ToType → Set N}
    (m : OrdEmbSeg 𝔨 ls eM target) {c : κ.ord.ToType} (hm_dom : m.dom = Iio c)
    (htarget : ∀ (S : L.Substructure M), 𝔨.StrongSub S → #S ≤ max ls #(Iic c) →
      ∀ (f : S ↪[L] N), 𝔨.IsStrongEmb f → ∃ (S' : L.Substructure M) (_ : 𝔨.StrongSub S')
        (hSS' : S ≤ S') (_ : #S' ≤ max ls #(Iic c)) (f' : S' ↪[L] N), 𝔨.IsStrongEmb f' ∧
          (∀ x : S, f' ⟨x.1, hSS' x.2⟩ = f x) ∧ target c ⊆ range f') :
    ∃ m' : OrdEmbSeg 𝔨 ls eM target, m.le m' ∧ c ∈ m'.dom := by
  classical
  let μ := max ls #(Iic c); have hμ : ℵ₀ ≤ μ := hls.trans (le_max_left _ _)
  have hμ_lt : μ < κ := max_lt hκ (card_Iic_ord_lt (hls.trans hκ.le) c)
  have hm_lt {x} (hx : x ∈ m.dom) : x < c := mem_Iio.mp (hm_dom ▸ hx)
  have hstep1 : ∃ (S₁ : L.Substructure M) (_ : 𝔨.StrongSub S₁) (_ : #S₁ ≤ μ)
      (hSub₁ : ∀ i ∈ m.dom, m.SM i ≤ S₁) (_ : eM c ∈ S₁) (emb₁ : S₁ ↪[L] N), 𝔨.IsStrongEmb emb₁ ∧
        ∀ i (hi : i ∈ m.dom) (x : m.SM i), emb₁ ⟨x.1, hSub₁ i hi x.2⟩ = m.emb i hi x := by
    by_cases hdom_e : m.dom = ∅
    · obtain ⟨S₀, hS₀_m, hS₀_s, hS₀_c⟩ := hAEC.hasLSNumber M hM {eM c}
      have h1 : #({eM c} : Set M) ≤ ls := by simpa using one_le_aleph0.trans hls
      have hS₀_le : #S₀ ≤ μ := hS₀_c.trans (max_le (h1.trans (le_max_left _ _)) (le_max_left _ _))
      obtain ⟨emb₀, hemb₀⟩ := hHomN.embed_of_card_lt hAEC hls hκ hJEP hS₀_s.mem (hS₀_le.trans_lt
        hμ_lt); exact ⟨S₀, hS₀_s, hS₀_le, fun _ h ↦ absurd h (hdom_e ▸ notMem_empty _), hS₀_m rfl,
        emb₀, hemb₀, fun _ h ↦ absurd h (hdom_e ▸ notMem_empty _)⟩
    · have : Nonempty (↥m.dom) := nonempty_coe_sort.mpr (nonempty_iff_ne_empty.mpr hdom_e)
      let S_ord : ↥m.dom →o L.Substructure M := ⟨fun i ↦ m.SM i.1, fun _ j h ↦ m.SM_mono j.2 h⟩
      let Sb := ⨆ i, S_ord i
      have hSb_str := hAEC.hasChainUnion.2 S_ord.monotone hM fun i ↦ m.SM_strong i.1 i.2
      have hSb_le : #Sb ≤ μ := card_iSup_sub_le hμ ((mk_subtype_mono fun _ h ↦ Iio_subset_Iic_self
        (hm_dom ▸ h)).trans (le_max_right _ _)) S_ord fun i ↦ (m.SM_card i.1 i.2).trans <|
        max_le_max_left _ <| mk_subtype_mono fun _ h ↦ Iic_subset_Iic.mpr (hm_lt i.2).le h
      obtain ⟨eb, heb, heb_c⟩ := iSup_strongEmb_of_compatible hAEC hM hN S_ord
        (fun i ↦ m.SM_strong i.1 i.2) (fun i ↦ m.emb i.1 i.2) (fun i ↦ m.emb_strong i.1 i.2)
        fun _ j hij x ↦ m.emb_comm j.2 hij x
      obtain ⟨S₁, hS₁_sub, hS₁_str, hS₁_card⟩ := hAEC.hasLSNumber M hM (insert (eM c) (Sb : Set M))
      have hS₁_le := lsInsertCard hμ (le_max_left _ _) hSb_le (eM c) hS₁_card
      have hSb_S₁ : Sb ≤ S₁ := fun _ hz ↦ hS₁_sub (mem_insert_of_mem _ hz)
      obtain ⟨emb₁, hemb₁, hcomm₁⟩ := ((isModelHomogeneous_iff _ _ _).mp hHomN).2 hSb_str.mem
        hS₁_str.mem (hS₁_le.trans_lt hμ_lt) (hAEC.hasCoherence hM hSb_S₁ hSb_str hS₁_str) heb
      exact ⟨S₁, hS₁_str, hS₁_le, fun i hi ↦ (le_iSup S_ord ⟨i, hi⟩).trans hSb_S₁,
        hS₁_sub (mem_insert _ _), emb₁, hemb₁, fun i hi x ↦ (DFunLike.congr_fun hcomm₁
          ⟨x.1, le_iSup S_ord ⟨i, hi⟩ x.2⟩).trans (DFunLike.congr_fun (heb_c ⟨i, hi⟩) x)⟩
  obtain ⟨S₁, hS₁_str, hS₁_le, hm_S₁, heMc, emb₁, hemb₁, hemb₁_comm⟩ := hstep1
  obtain ⟨Sc, hScs, hS₁_Sc, hScle, emb_c, hemb_c, hembc_comm, hcov_c⟩ :=
    htarget S₁ hS₁_str hS₁_le emb₁ hemb₁
  let S' i := if i < c then m.SM i else Sc
  have hSl {i} (hi : i ∈ m.dom) : S' i = m.SM i := ite_eq_left (hm_lt hi)
  have hSc : S' c = Sc := ite_eq_right (lt_irrefl c)
  have hor {x} (hx : x ∈ Iic c) : x ∈ m.dom ∨ x = c :=
    (lt_or_eq_of_le (mem_Iic.mp hx)).imp (fun h ↦ hm_dom ▸ mem_Iio.mpr h) id
  have hmono' : ∀ ⦃i j⦄, j ∈ Iic c → i ≤ j → S' i ≤ S' j := fun i j hj hij ↦ by
    rcases hor hj with hm | rfl
    · rw [hSl (m.isLower hij hm), hSl hm]; exact m.SM_mono hm hij
    · rcases hor hij with hm | rfl; · rw [hSl hm, hSc]; exact (hm_S₁ i hm).trans hS₁_Sc
      · rfl
  let emb' i (hi : i ∈ Iic c) : S' i ↪[L] N :=
    if hm : i ∈ m.dom then (m.emb i hm).comp (Substructure.inclusion (hSl hm).le)
    else emb_c.comp (Substructure.inclusion ((hor hi).resolve_left hm ▸ hSc).le)
  refine ⟨{
    dom := Iic c, isLower := IsLowerSet.Iic c, SM := S', SM_mono := hmono', emb := emb',
    SM_strong := fun i hi ↦ (hor hi).elim (fun hm ↦ (hSl hm).symm ▸ m.SM_strong i hm)
      (· ▸ hSc.symm ▸ hScs),
    SM_card := fun i hi ↦ (hor hi).elim (fun hm ↦ (hSl hm).symm ▸ m.SM_card i hm)
      (· ▸ hSc.symm ▸ hScle),
    covM := fun i hi ↦ (hor hi).elim (fun hm ↦ (hSl hm).symm ▸ m.covM i hm)
      (· ▸ hSc.symm ▸ hS₁_Sc heMc),
    emb_strong := fun i hi ↦ by
      dsimp only [emb']; split_ifs with hm
      exacts [strong_subCast (hSl hm) (m.SM_strong i hm).mem hN (m.emb_strong i hm),
        strong_subCast ((hor hi).resolve_left hm ▸ hSc) hScs.mem hN hemb_c],
    emb_comm := fun {i j} hj hij x ↦ by
      by_cases hj_m : j ∈ m.dom <;> by_cases hi_m : i ∈ m.dom
      · simp only [emb', dite_eq_left hj_m, dite_eq_left hi_m]
        exact m.emb_comm hj_m hij ⟨x.1, (hSl hi_m).le x.2⟩
      · exact absurd (m.isLower hij hj_m) hi_m
      · rcases (hor hj).resolve_left hj_m with rfl
        simp only [emb', dite_eq_right hj_m, dite_eq_left hi_m, Embedding.comp_apply]
        exact (hembc_comm ⟨x.1, hm_S₁ i hi_m ((hSl hi_m).le x.2)⟩).trans
          (hemb₁_comm i hi_m ⟨x.1, (hSl hi_m).le x.2⟩)
      · simp only [emb', dite_eq_right hj_m, dite_eq_right hi_m]; rfl,
    covN := fun i hi ↦ by
      dsimp only [emb']; split_ifs with hm
      · exact fun y hy ↦ let ⟨x, hx⟩ := m.covN i hm hy; ⟨⟨x.1, (hSl hm).ge x.2⟩, hx⟩
      · rcases (hor hi).resolve_left hm with rfl
        exact fun y hy ↦ let ⟨x, hx⟩ := hcov_c hy; ⟨⟨x.1, hSc.ge x.2⟩, hx⟩ },
    ⟨fun _ hi ↦ (hm_lt hi).le, fun _ hi ↦ (hSl hi).symm, fun _ hi _ ↦ by
      dsimp only [emb']; rw [dite_eq_left hi]; rfl⟩, mem_Iic.mpr le_rfl⟩
private lemma OrdEmbSeg.exists_full {𝔨 : StructureClass.{u, v, w} L} {ls κ : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ) (hJEP : HasJointEmbedding 𝔨)
    {M N : Type w} [L.Structure M] [L.Structure N] (hM : 𝔨.Mem M) (hN : 𝔨.Mem N)
    (hHomN : IsModelHomogeneous 𝔨 κ N) (eM : κ.ord.ToType ≃ M) (target : κ.ord.ToType → Set N)
    (htarget : ∀ (c : κ.ord.ToType) (S : L.Substructure M), 𝔨.StrongSub S →
      #S ≤ max ls #(Iic c) → ∀ (f : S ↪[L] N), 𝔨.IsStrongEmb f →
        ∃ (S' : L.Substructure M) (_ : 𝔨.StrongSub S') (hSS' : S ≤ S')
          (_ : #S' ≤ max ls #(Iic c)) (f' : S' ↪[L] N), 𝔨.IsStrongEmb f' ∧
            (∀ x : S, f' ⟨x.1, hSS' x.2⟩ = f x) ∧ target c ⊆ range f') :
    ∃ f : M ↪[L] N, 𝔨.IsStrongEmb f ∧ ∀ i, target i ⊆ range f := by
  have : Nonempty (OrdEmbSeg 𝔨 ls eM target) := ⟨{
    dom := ∅, SM := fun _ ↦ ⊥, isLower := fun _ _ _ h ↦ (notMem_empty _ h).elim,
    SM_strong := fun _ h ↦ (notMem_empty _ h).elim, SM_card := fun _ h ↦ (notMem_empty _ h).elim,
    SM_mono := fun _ _ h _ ↦ (notMem_empty _ h).elim, covM := fun _ h ↦ (notMem_empty _ h).elim,
    emb := fun _ h ↦ (notMem_empty _ h).elim, emb_strong := fun _ h ↦ (notMem_empty _ h).elim,
    emb_comm := fun _ _ h _ _ ↦ (notMem_empty _ h).elim,
    covN := fun _ h ↦ (notMem_empty _ h).elim }⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_nonempty_chains_bounded (r := OrdEmbSeg.le (𝔨 := 𝔨)
    (ls := ls) (eM := eM) (target := target)) OrdEmbSeg.chainBound fun h₁₂ h₂₃ ↦
      OrdEmbSeg.le_trans h₁₂ h₂₃
  have hm_univ : m.dom = Set.univ := lower_eq_univ_of_maximal OrdEmbSeg.dom OrdEmbSeg.isLower
    (fun _ _ h ↦ h.choose) hm_max fun a c ha ↦ OrdEmbSeg.extend hAEC hls hκ hJEP hM hN hHomN a ha
      (htarget c)
  have : Nonempty κ.ord.ToType := ⟨Ordinal.ToType.mk ⟨0, lt_ord.mpr
    (by rw [Ordinal.card_zero]; exact (aleph0_pos.trans_le hls).trans hκ)⟩⟩
  have hmem i : i ∈ m.dom := hm_univ ▸ mem_univ i
  let S_ord : κ.ord.ToType →o L.Substructure M := ⟨m.SM, fun _ _ h ↦ m.SM_mono (hmem _) h⟩
  obtain ⟨F, hF_str, hF_comm⟩ := iSup_strongEmb_of_compatible hAEC hM hN S_ord
    (fun i ↦ m.SM_strong i (hmem i)) (fun i ↦ m.emb i (hmem i)) (fun i ↦ m.emb_strong i (hmem i))
    fun i j hij x ↦ m.emb_comm (hmem j) hij x
  have hSup_top : (⨆ i, S_ord i : L.Substructure M) = ⊤ := Substructure.ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ le_iSup S_ord (eM.symm x)
      (by have hx := m.covM (eM.symm x) (hmem _); rwa [eM.apply_symm_apply] at hx)⟩
  let eTop : M ≃[L] ↥(⨆ i, S_ord i : L.Substructure M) :=
    (subEqEquiv hSup_top.symm).comp Substructure.topEquiv.symm
  have hSup_str := hAEC.hasChainUnion.2 S_ord.monotone hM fun i ↦ m.SM_strong i (hmem i)
  refine ⟨F.comp eTop.toEmbedding, 𝔨.isStrongEmb_comp hM hSup_str.mem hN
    (𝔨.isStrongEmb_equiv hM eTop) hF_str, fun i y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := m.covN i (hmem i) hy; exact ⟨z.1, by
    change F (eTop z.1) = y
    rw [show eTop z.1 = Substructure.inclusion (le_iSup S_ord i) z from Subtype.ext rfl,
      ← Embedding.comp_apply F, hF_comm i, hz]⟩

/-- **Universality of model-homogeneous models**: in any AEC with JEP and $\kappa > \mathrm{ls}
\ge \aleph_0$, every $\kappa$-model-homogeneous model strongly embeds every member of cardinality
$\le \kappa$. -/
theorem IsModelHomogeneous.universal_of_card_le {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hJEP : HasJointEmbedding 𝔨) {M N : Type w} [L.Structure M] [L.Structure N]
    (hM : 𝔨.Mem M) (hMle : #M ≤ κ) (hHom : IsModelHomogeneous 𝔨 κ N) :
    ∃ f : M ↪[L] N, 𝔨.IsStrongEmb f := by
  rcases lt_or_eq_of_le hMle with hMlt | hMeq
  · exact hHom.embed_of_card_lt hAEC hls hκ hJEP hM hMlt
  · obtain ⟨eM⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans hMeq.symm)
    obtain ⟨f, hf, _⟩ := OrdEmbSeg.exists_full hAEC hls hκ hJEP hM hHom.mem hHom eM (fun _ ↦ ∅)
      fun _ S hS hSc f hf ↦ ⟨S, hS, le_rfl, hSc, f, hf, fun _ ↦ rfl, empty_subset _⟩
    exact ⟨f, hf⟩

/-- Every $\kappa$-model-homogeneous model in an AEC with JEP and $\kappa > \mathrm{ls} \ge
\aleph_0$ is $\kappa$-universal. -/
theorem IsModelHomogeneous.isUniversalModel {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hJEP : HasJointEmbedding 𝔨) {N : Type w} [L.Structure N] (hHom : IsModelHomogeneous 𝔨 κ N) :
    IsUniversalModel 𝔨 κ N := (isUniversalModel_iff _ _ _).mpr
  ⟨hHom.mem, fun hM hMle ↦ hHom.universal_of_card_le hAEC hls hκ hJEP hM hMle⟩

/-- **Universality of Galois-saturated models**: in any AEC with JEP and $\kappa > \mathrm{ls} \ge
\aleph_0$, every $\kappa$-Galois saturated model strongly embeds every member of cardinality
$\le \kappa$. -/
theorem IsGaloisSaturated.universal_of_card_le {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hJEP : HasJointEmbedding 𝔨) {M N : Type w} [L.Structure M] [L.Structure N]
    (hM : 𝔨.Mem M) (hMle : #M ≤ κ) (hSat : IsGaloisSaturated 𝔨 κ N) :
    ∃ f : M ↪[L] N, 𝔨.IsStrongEmb f :=
  (hSat.isModelHomogeneous hAEC hls hκ).universal_of_card_le hAEC hls hκ hJEP hM hMle

/-- Every $\kappa$-Galois saturated model in an AEC with JEP and $\kappa > \mathrm{ls} \ge
\aleph_0$ is $\kappa$-universal. -/
theorem IsGaloisSaturated.isUniversalModel {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hJEP : HasJointEmbedding 𝔨) {N : Type w} [L.Structure N] (hSat : IsGaloisSaturated 𝔨 κ N) :
    IsUniversalModel 𝔨 κ N :=
  (hSat.isModelHomogeneous hAEC hls hκ).isUniversalModel hAEC hls hκ hJEP

/-- **Uniqueness of $\kappa$-model-homogeneous models**: in any AEC with JEP and $\kappa >
\mathrm{ls} \ge \aleph_0$, any two $\kappa$-model-homogeneous models of cardinality $\kappa$ are
isomorphic. -/
theorem aecModelHomogeneous_uniqueness {𝔨 : StructureClass.{u, v, w} L} {ls κ : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ) (hJEP : HasJointEmbedding 𝔨)
    {M N : Type w} [L.Structure M] [L.Structure N] (hM : 𝔨.Mem M) (hN : 𝔨.Mem N)
    (hMcard : #M = κ) (hNcard : #N = κ)
    (hHomM : IsModelHomogeneous 𝔨 κ M) (hHomN : IsModelHomogeneous 𝔨 κ N) :
    Nonempty (M ≃[L] N) := by
  classical
  obtain ⟨eM⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans hMcard.symm)
  obtain ⟨eN⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans hNcard.symm)
  obtain ⟨f, _, hf_cov⟩ := OrdEmbSeg.exists_full hAEC hls hκ hJEP hM hN hHomN eM (fun i ↦ {eN i})
    fun c S₁ hS₁ hS₁_le f₁ hf₁ ↦ by
      let μ := max ls #(Iic c); have hμ : ℵ₀ ≤ μ := hls.trans (le_max_left _ _)
      have hμ_lt : μ < κ := max_lt hκ (card_Iic_ord_lt (hls.trans hκ.le) c)
      let T₁ := f₁.toHom.range; have hT₁_le : #T₁ ≤ μ :=
        (mk_congr f₁.equivRange.symm.toEquiv).trans_le hS₁_le
      have hT₁_str := (𝔨.isStrongEmb_iff_strongSub_range hS₁.mem hN f₁).mp hf₁
      obtain ⟨T₂, hT₂_sub, hT₂_str, hT₂_card⟩ := hAEC.hasLSNumber N hN (insert (eN c) (T₁ : Set N))
      have hT₂_le := lsInsertCard hμ (le_max_left _ _) hT₁_le (eN c) hT₂_card
      have hT₁_T₂ : T₁ ≤ T₂ := fun z hz ↦ hT₂_sub (mem_insert_of_mem _ hz)
      obtain ⟨k, hk, hk_comm⟩ := ((isModelHomogeneous_iff _ _ _).mp hHomM).2 hT₁_str.mem
        hT₂_str.mem (hT₂_le.trans_lt hμ_lt) (hAEC.hasCoherence hN hT₁_T₂ hT₁_str hT₂_str)
        (𝔨.isStrongEmb_comp hT₁_str.mem hS₁.mem hM
          (𝔨.isStrongEmb_equiv hT₁_str.mem f₁.equivRange.symm) hS₁.isStrongEmb)
      let Sc := k.toHom.range
      have hScs := (𝔨.isStrongEmb_iff_strongSub_range hT₂_str.mem hM k).mp hk
      have hScle : #Sc ≤ μ := (mk_congr k.equivRange.symm.toEquiv).trans_le hT₂_le
      have hk_img (x : S₁) : k ⟨f₁ x, hT₁_T₂ ⟨x, rfl⟩⟩ = x.1 := by
        have h1 := DFunLike.congr_fun hk_comm (f₁.equivRange x)
        change k (Substructure.inclusion hT₁_T₂ (f₁.equivRange x)) =
          S₁.subtype (f₁.equivRange.symm (f₁.equivRange x)) at h1
        rwa [f₁.equivRange.symm_apply_apply] at h1
      have hS₁_Sc : S₁ ≤ Sc := fun x hx ↦ ⟨⟨f₁ ⟨x, hx⟩, hT₁_T₂ ⟨⟨x, hx⟩, rfl⟩⟩, hk_img ⟨x, hx⟩⟩
      refine ⟨Sc, hScs, hS₁_Sc, hScle, T₂.subtype.comp k.equivRange.symm.toEmbedding,
        𝔨.isStrongEmb_comp hScs.mem hT₂_str.mem hN
          (𝔨.isStrongEmb_equiv hScs.mem k.equivRange.symm) hT₂_str.isStrongEmb,
        fun x ↦ ?_, fun _ hy ↦ ?_⟩
      · have hkeq : k.equivRange ⟨f₁ x, hT₁_T₂ ⟨x, rfl⟩⟩ = ⟨x.1, hS₁_Sc x.2⟩ :=
          Subtype.ext (hk_img x); change T₂.subtype (k.equivRange.symm ⟨x.1, hS₁_Sc x.2⟩) = f₁ x
        rw [← hkeq, k.equivRange.symm_apply_apply]; rfl
      · obtain rfl := mem_singleton_iff.mp hy; let y₀ : T₂ := ⟨eN c, hT₂_sub (mem_insert _ _)⟩
        exact ⟨k.equivRange y₀, congrArg T₂.subtype (k.equivRange.symm_apply_apply y₀)⟩
  exact ⟨⟨Equiv.ofBijective f ⟨f.injective, fun y ↦
    let ⟨x, hx⟩ := hf_cov (eN.symm y) (eN.apply_symm_apply y).symm; ⟨x, hx⟩⟩, f.map_fun, f.map_rel⟩⟩

/-- **Uniqueness of $\kappa$-Galois-saturated models**: in any AEC with amalgamation, JEP, and
$\kappa > \mathrm{ls} \ge \aleph_0$, any two $\kappa$-Galois saturated models of cardinality
$\kappa$ are isomorphic. -/
theorem aecGaloisSaturated_uniqueness_modelHomog {𝔨 : StructureClass.{u, v, w} L}
    {ls κ : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls) (hκ : ls < κ)
    (hAP : HasAmalgamation 𝔨) (hJEP : HasJointEmbedding 𝔨) {M N : Type w} [L.Structure M]
    [L.Structure N] (hM : 𝔨.Mem M) (hN : 𝔨.Mem N) (hMcard : #M = κ) (hNcard : #N = κ)
    (hSatM : IsGaloisSaturated 𝔨 κ M) (hSatN : IsGaloisSaturated 𝔨 κ N) :
    Nonempty (M ≃[L] N) :=
  aecModelHomogeneous_uniqueness hAEC hls hκ hJEP hM hN hMcard hNcard
    ((isGaloisSaturated_iff_isModelHomogeneous hAEC hls hκ hAP M).mp hSatM)
    ((isGaloisSaturated_iff_isModelHomogeneous hAEC hls hκ hAP N).mp hSatN)

end UniversalityAndUniqueness

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def emptyEmb {A B : Type w} [Language.empty.Structure A] [Language.empty.Structure B]
    (f : A ↪ B) : A ↪[Language.empty] B := ⟨f, fun g _ ↦ g.elim, fun r _ ↦ r.elim⟩
private noncomputable def emptyPiecewise {A B C : Type w} (f : A ↪ B) (φ : A ↪ C)
    (ψ : ↥(range f)ᶜ ↪ C) (hdisj : ∀ a b, φ a ≠ ψ b) : B ↪ C := by
  classical
  refine ⟨fun y ↦ if hy : y ∈ range f then φ hy.choose else ψ ⟨y, hy⟩, fun y₁ y₂ h ↦ ?_⟩
  dsimp only at h; split_ifs at h with h₁ h₂
  exacts [(h₁.choose_spec.symm.trans (congrArg f (φ.injective h))).trans h₂.choose_spec,
    absurd h (hdisj _ _), absurd h.symm (hdisj _ _), Subtype.ext_iff.mp (ψ.injective h)]
private lemma emptyPiecewise_apply {A B C : Type w} (f : A ↪ B) (φ : A ↪ C)
    (ψ : ↥(range f)ᶜ ↪ C) (hdisj : ∀ a b, φ a ≠ ψ b) (a : A) :
    emptyPiecewise f φ ψ hdisj (f a) = φ a := by
  classical
  have hx : f a ∈ range f := ⟨a, rfl⟩
  change (if hy : f a ∈ range f then φ hy.choose else ψ ⟨f a, hy⟩) = φ a
  rw [dite_eq_left hx, f.injective hx.choose_spec]
private noncomputable def emptyInfElemEmb {M N : Type w} [Language.empty.Structure M]
    [Language.empty.Structure N] [Infinite M]
    (f : M ↪[Language.empty] N) : M ↪ₑ[Language.empty] N := by
  classical
  refine f.toElementaryEmbedding fun n φ x a ha ↦ ?_
  by_cases har : ∃ i : Fin n, f (x i) = a; · obtain ⟨i, rfl⟩ := har; exact ⟨x i, ha⟩
  obtain ⟨b, _, hb⟩ := (infinite_univ (α := M)).exists_notMem_finset (Finset.univ.image x)
  let e : N ≃[Language.empty] N := ⟨Equiv.swap a (f b), fun f _ ↦ f.elim, fun r _ ↦ r.elim⟩
  have hsn : ⇑e.toElementaryEmbedding ∘ Fin.snoc (⇑f ∘ x) a = Fin.snoc (⇑f ∘ x) (f b) := by
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Function.comp_apply, Fin.snoc_last, Fin.snoc_last]; exact Equiv.swap_apply_left a (f b)
    · rw [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ har ⟨j, h⟩) fun h ↦ hb (Finset.mem_image.mpr ⟨j,
          Finset.mem_univ j, f.injective h⟩)
  exact ⟨b, (show (⇑e.toElementaryEmbedding ∘ default : Empty → N) = default from funext (·.elim))
    ▸ hsn ▸ (e.toElementaryEmbedding.map_boundedFormula φ default (Fin.snoc (f ∘ x) a)).mpr ha⟩
private lemma emptyInf_of_mem {A : Type w} [Language.empty.Structure A]
    (h : (ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory).Mem A) : Infinite A :=
  (model_infiniteTheory_iff _).mp ((ofTheoryElem_mem_iff _ A).mp h).2
private lemma emptyInfMem {A : Type w} [Language.empty.Structure A] [Infinite A] :
    (ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory).Mem A :=
  (ofTheoryElem_mem_iff _ A).mpr ⟨inferInstance, (model_infiniteTheory_iff _).mpr inferInstance⟩
private lemma emptyInfStrong {A B : Type w} [Language.empty.Structure A]
    [Language.empty.Structure B] [Infinite A] (f : A ↪[Language.empty] B) :
    (ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory).IsStrongEmb f :=
  (ofTheoryElem_isStrongEmb_iff _ f).mpr ⟨emptyInfElemEmb f, by ext; rfl⟩

/-- The elementary class of infinite sets in `Language.empty` has the amalgamation property. -/
theorem hasAmalgamation_ofTheoryElem_empty_infinite :
    HasAmalgamation (ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory) := by
  refine (hasAmalgamation_iff _).mpr fun {M N₁ N₂} _ _ _ _ hN₁ hN₂ {f₁ f₂} _ _ ↦ ?_
  have := emptyInf_of_mem hN₁; have := emptyInf_of_mem hN₂
  let P : Type w := N₁ ⊕ ↥(range f₂)ᶜ; let _ : Language.empty.Structure P := emptyStructure
  have : Infinite P := Infinite.of_injective Sum.inl Sum.inl_injective
  let hd : ∀ a b, (f₁.toEmbedding.trans Function.Embedding.inl) a ≠ (Sum.inr b : P) :=
    fun _ _ ↦ Sum.inl_ne_inr
  let g₁ := emptyEmb (B := P) Function.Embedding.inl
  let g₂ := emptyEmb (emptyPiecewise f₂.toEmbedding _ ⟨Sum.inr, Sum.inr_injective⟩ hd)
  exact ⟨P, inferInstance, emptyInfMem, g₁, g₂, emptyInfStrong g₁, emptyInfStrong g₂,
    DFunLike.ext _ _ fun x ↦ (emptyPiecewise_apply _ _ _ hd x).symm⟩

/-- The elementary class of infinite sets in `Language.empty` has the joint embedding property. -/
theorem hasJointEmbedding_ofTheoryElem_empty_infinite :
    HasJointEmbedding (ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory) := by
  refine (hasJointEmbedding_iff _).mpr fun {M₁ M₂} _ _ hM₁ hM₂ ↦ ?_
  have := emptyInf_of_mem hM₁; have := emptyInf_of_mem hM₂
  let P : Type w := M₁ ⊕ M₂; let _ : Language.empty.Structure P := emptyStructure
  have : Infinite P := Infinite.of_injective Sum.inl Sum.inl_injective
  exact ⟨P, inferInstance, emptyInfMem, emptyEmb (B := P) Function.Embedding.inl,
    emptyEmb (B := P) Function.Embedding.inr, emptyInfStrong _, emptyInfStrong _⟩

/-- Any infinite set of cardinality $\kappa \ge \aleph_0$ is $\kappa$-model-homogeneous in the
elementary class of infinite `Language.empty`-structures. -/
theorem isModelHomogeneous_ofTheoryElem_empty_infinite {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    {N : Type w} [Language.empty.Structure N] (hNcard : #N = κ) :
    IsModelHomogeneous (ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory) κ N := by
  have : Infinite N := infinite_iff.mpr (hNcard ▸ hκ)
  refine (isModelHomogeneous_iff _ _ _).mpr ⟨emptyInfMem, fun {M M'} _ _ _ hM' hM'lt {f h} _ _ ↦ ?_⟩
  have := emptyInf_of_mem hM'; have hRng : #(range h) < #N :=
    (mk_range_le.trans (mk_le_of_injective f.injective)).trans_lt (hNcard.symm ▸ hM'lt)
  obtain ⟨φ⟩ := (Cardinal.le_def _ _).mp ((mk_subtype_le _).trans
    (hM'lt.le.trans ((mk_compl_of_infinite _ hRng).trans hNcard).ge))
  let hd : ∀ a b, h a ≠ (φ.trans (Function.Embedding.subtype _)) b := fun a b e ↦ (φ b).2 ⟨a, e⟩
  let g := emptyEmb (emptyPiecewise f.toEmbedding h.toEmbedding _ hd)
  exact ⟨g, emptyInfStrong g, DFunLike.ext _ _ fun x ↦ emptyPiecewise_apply _ _ _ hd x⟩

/-- Any infinite set of cardinality $\kappa > \aleph_0$ is $\kappa$-Galois-saturated in the
elementary class of infinite `Language.empty`-structures. -/
theorem isGaloisSaturated_ofTheoryElem_empty_infinite {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    {N : Type w} [Language.empty.Structure N] (hNcard : #N = κ) :
    IsGaloisSaturated (ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory) κ N :=
  (isGaloisSaturated_iff_isModelHomogeneous (isAEC_ofTheoryElem_of_card_le
    Language.empty.infiniteTheory le_rfl (by simp)) le_rfl hκ
    hasAmalgamation_ofTheoryElem_empty_infinite N).mpr
      (isModelHomogeneous_ofTheoryElem_empty_infinite hκ.le hNcard)

/-- Non-vacuity witness at $\kappa = \aleph_1$ and $\mathrm{ls} = \aleph_0$: two distinct models of
`Language.empty.infiniteTheory` of cardinality $\aleph_1$ are $\aleph_1$-Galois saturated,
$\aleph_1$-model-homogeneous, $\aleph_1$-universal, and isomorphic. -/
theorem empty_infiniteTheory_aleph1_uniqueness_witness :
    let 𝔨 := ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory
    let M : Type w := (ℵ_ 1 : Cardinal.{w}).ord.ToType; let N : Type w := Option M
    let _ := (Language.emptyStructure : Language.empty.Structure M)
    let _ := (Language.emptyStructure : Language.empty.Structure N)
    HasAmalgamation 𝔨 ∧ HasJointEmbedding 𝔨 ∧ IsGaloisSaturated 𝔨 (ℵ_ 1) M ∧
      IsModelHomogeneous 𝔨 (ℵ_ 1) M ∧ IsUniversalModel 𝔨 (ℵ_ 1) M ∧
      IsGaloisSaturated 𝔨 (ℵ_ 1) N ∧ Nonempty (M ≃[Language.empty] N) := by
  intro 𝔨 M N _ _; have hAEC : 𝔨.IsAEC (ℵ₀ : Cardinal.{w}) := isAEC_ofTheoryElem_of_card_le
    Language.empty.infiniteTheory le_rfl (by simp); have hMc : #M = (ℵ_ 1 : Cardinal.{w}) :=
    mk_ord_toType (ℵ_ 1); have hNc : #N = (ℵ_ 1 : Cardinal.{w}) := by rw [mk_option, hMc,
    add_eq_left (aleph0_le_aleph 1) (one_le_aleph0.trans (aleph0_le_aleph 1))]
  have hSM := isGaloisSaturated_ofTheoryElem_empty_infinite aleph0_lt_aleph_one hMc
  have hSN := isGaloisSaturated_ofTheoryElem_empty_infinite aleph0_lt_aleph_one hNc
  have hHM := isModelHomogeneous_ofTheoryElem_empty_infinite (aleph0_le_aleph 1) hMc
  exact ⟨hasAmalgamation_ofTheoryElem_empty_infinite, hasJointEmbedding_ofTheoryElem_empty_infinite,
    hSM, hHM, hHM.isUniversalModel hAEC le_rfl aleph0_lt_aleph_one
      hasJointEmbedding_ofTheoryElem_empty_infinite, hSN, aecGaloisSaturated_uniqueness_modelHomog
      hAEC le_rfl aleph0_lt_aleph_one hasAmalgamation_ofTheoryElem_empty_infinite
      hasJointEmbedding_ofTheoryElem_empty_infinite hSM.mem hSN.mem hMc hNc hSM hSN⟩

/-- Sharpness witness: a finite model `PUnit` in `ofTheorySub (∅ : Language.empty.Theory)` is not
$\aleph_1$-Galois saturated. -/
theorem not_isGaloisSaturated_ofTheorySub_empty_punit :
    let _ : Language.empty.Structure (PUnit : Type w) := Language.emptyStructure
    ¬ IsGaloisSaturated (ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)) (ℵ_ 1)
        (PUnit : Type w) := by
  intro _ hSat; obtain ⟨hPUnit, hsat⟩ := (isGaloisSaturated_iff _ _ _).mp hSat
  let _ : Language.empty.Structure (ULift.{w} Bool) := Language.emptyStructure
  have hBool : (ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)).Mem (ULift.{w} Bool) :=
    (ofTheorySub_mem_iff _ _).mpr ⟨⟨ULift.up false⟩, ⟨fun _ h ↦ absurd h (notMem_empty _)⟩⟩
  let emb := emptyEmb ⟨fun (_ : PUnit.{w + 1}) ↦ ULift.up false, fun _ _ _ ↦ rfl⟩
  obtain ⟨b, Q, strQ, _, _, g₂, _, _, hemb, htup⟩ := hsat hPUnit
    (by rw [mk_punit]; exact one_lt_aleph0.trans aleph0_lt_aleph_one)
    (ofTheorySub_isStrongEmb _ (Embedding.refl _ _))
    (GaloisTriple.ofElt (ULift.{w} Bool) hBool emb (ofTheorySub_isStrongEmb _ emb) (ULift.up true))
  let _ := strQ; let g₂' : ULift.{w} Bool ↪[Language.empty] Q := g₂
  rw [Subsingleton.elim b PUnit.unit] at htup
  cases g₂'.injective ((DFunLike.congr_fun hemb PUnit.unit).symm.trans (congrFun htup ()))

/-- Sharpness witness for the cardinal parameter: `ℕ` is not $\aleph_1$-Galois saturated in
`ofTheoryElem Language.empty.infiniteTheory`. -/
theorem not_isGaloisSaturated_ofTheoryElem_empty_infinite_nat :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    ¬ IsGaloisSaturated (ofTheoryElem.{0, 0, 0} Language.empty.infiniteTheory) (ℵ_ 1) ℕ := by
  intro _ hSat; obtain ⟨hNat, hsat⟩ := (isGaloisSaturated_iff _ _ _).mp hSat
  let _ : Language.empty.Structure (Option ℕ) := Language.emptyStructure
  let emb := emptyEmb (Function.Embedding.some : ℕ ↪ Option ℕ)
  obtain ⟨b, Q, strQ, _, _, g₂, _, _, hemb, htup⟩ := hsat hNat (by rw [mk_nat]; exact
    aleph0_lt_aleph_one) (emptyInfStrong (Embedding.refl _ _))
    (GaloisTriple.ofElt (Option ℕ) emptyInfMem emb (emptyInfStrong emb) none)
  let _ := strQ; let g₂' : Option ℕ ↪[Language.empty] Q := g₂; exact Option.some_ne_none b
    (g₂'.injective ((DFunLike.congr_fun hemb b).symm.trans (congrFun htup ())))

/-- Negative witness: `ofTheoryElem (∅ : Theory.propFlagLanguage.Theory)` fails
`HasJointEmbedding`. -/
theorem not_hasJointEmbedding_ofTheoryElem_propFlag :
    ¬ HasJointEmbedding (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory)) := by
  intro hJEP; rw [hasJointEmbedding_iff] at hJEP
  let 𝔨 := ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory)
  let sT := Theory.propFlagTrueStructure.{w} PUnit.{w + 1}
  let sF := Theory.propFlagFalseStructure.{w} PUnit.{w + 1}
  have hmem (s : Theory.propFlagLanguage.Structure PUnit.{w + 1}) :
      @StructureClass.Mem _ 𝔨 PUnit.{w + 1} s := (@ofTheoryElem_mem_iff.{0, 0, w} _ _ _ s).mpr
    ⟨⟨PUnit.unit⟩, ⟨fun _ h ↦ absurd h (notMem_empty _)⟩⟩
  obtain ⟨P, strP, _, g₁, g₂, hg₁, hg₂⟩ :=
    @hJEP PUnit.{w + 1} PUnit.{w + 1} sT sF (hmem sT) (hmem sF)
  obtain ⟨e₁, _⟩ := (@ofTheoryElem_isStrongEmb_iff.{0, 0, w} _ _ _ _ sT strP g₁).mp hg₁
  obtain ⟨e₂, _⟩ := (@ofTheoryElem_isStrongEmb_iff.{0, 0, w} _ _ _ _ sF strP g₂).mp hg₂
  have hF : @Theory.Model _ PUnit.{w + 1} sF {Theory.propFlagSentence} :=
    (@ElementaryEmbedding.theory_model_iff _ PUnit.{w + 1} P sF strP e₂ _).mpr
      ((@ElementaryEmbedding.theory_model_iff _ PUnit.{w + 1} P sT strP e₁ _).mp
        (Theory.model_singleton_propFlagSentence_true.{w} PUnit.{w + 1}))
  exact (@Theory.propFlagFalseStructure_relMap_zero.{w} PUnit.{w + 1} finZeroElim).mp
    ((@Theory.realize_propFlagSentence_iff.{w} PUnit.{w + 1} sF).mp
      (((@Theory.model_iff _ PUnit.{w + 1} sF _).mp hF) _ (mem_singleton _)))

end Witnesses

end ModelTheory.AECHanfRadoSelection
