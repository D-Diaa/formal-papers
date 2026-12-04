module

public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.Basic
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Hypergraph Anti-Ramsey Numbers

This module develops the foundational theory of anti-Ramsey numbers $\mathrm{ar}(n, F)$ for finite
$r$-uniform hypergraphs (`TauCeti.UniformHypergraph`), establishing the fundamental sandwich
inequality
$$\mathrm{ex}(n, \{F \setminus e : e \in F\}) + 2 \le \mathrm{ar}(n, F) \le \mathrm{ex}(n, F) + 1$$
together with complete `simp` and definitional unfolding APIs and compiled sharpness witnesses
under standard Lean axioms.

## Main definitions

* `TauCeti.UniformHypergraph.IsRainbowEmbed`: an injective homomorphism `f : U → V` whose induced
  edge map is injective with respect to an edge coloring `χ : Finset V → α`.
* `TauCeti.UniformHypergraph.HasRainbowCopy`: existence of a rainbow embedding of `F` into `H`
  under `χ`.
* `TauCeti.UniformHypergraph.IsAntiRamseyNumber`: every surjective `m`-coloring of the edges of
  `complete r (Fin n)` yields a rainbow copy of `F`.
* `TauCeti.UniformHypergraph.antiRamseyNumber`: the minimum positive integer `m` satisfying
  `IsAntiRamseyNumber n F m`.
* `TauCeti.UniformHypergraph.eraseEdgeFamily`: the single-edge deletion forbidden family
  $\{F \setminus e : e \in F\}$.

## Main results

* `TauCeti.UniformHypergraph.antiRamseyNumber_le_singleTuranNumber_add_one`:
  $\mathrm{ar}(n, F) \le \mathrm{ex}(n, F) + 1$.
* `TauCeti.UniformHypergraph.turanNumber_eraseEdgeFamily_add_two_le_antiRamseyNumber`:
  $\mathrm{ex}(n, \{F \setminus e : e \in F\}) + 2 \le \mathrm{ar}(n, F)$ whenever
  $2 \le |E(F)|$ and $|V(F)| \le n$.
* `TauCeti.UniformHypergraph.antiRamseyNumber_twoEdgeThreeGraphFin4`: exact evaluation
  $\mathrm{ar}(4, F) = 2$ for the two-edge $3$-graph on four vertices, showing sharpness of the
  lower bound.
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Rainbow embeddings and rainbow copies -/

section Rainbow

variable {r : ℕ} {U V W α β : Type*} [DecidableEq V]

/-- A vertex map `f : U → V` is a **rainbow embedding** of `F` into `H` with respect to an
edge coloring `χ : Finset V → α` if `f` is an embedding of `F` into `H` and `χ` is injective on
the image edge set `{e.image f | e ∈ F.edges}`. -/
def IsRainbowEmbed (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    (χ : Finset V → α) (f : U → V) : Prop :=
  F.IsEmbed H f ∧ Set.InjOn χ ((F.edges.image (Finset.image f)) : Set (Finset V))

/-- Definitional unfolding of `F.IsRainbowEmbed H χ f`. -/
lemma isRainbowEmbed_def (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    (χ : Finset V → α) (f : U → V) :
    F.IsRainbowEmbed H χ f =
      (F.IsEmbed H f ∧ Set.InjOn χ ((F.edges.image (Finset.image f)) : Set (Finset V))) := by
  rfl

/-- Characterization of `F.IsRainbowEmbed H χ f`. -/
@[simp, grind =]
lemma isRainbowEmbed_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {χ : Finset V → α} {f : U → V} :
    F.IsRainbowEmbed H χ f ↔
      F.IsEmbed H f ∧ Set.InjOn χ ((F.edges.image (Finset.image f)) : Set (Finset V)) :=
  Iff.rfl

/-- Pointwise characterization of rainbow embeddings: `f` is an embedding and distinct edges of
`F` receive distinct colors under `χ`. -/
theorem isRainbowEmbed_iff_forall {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {χ : Finset V → α} {f : U → V} :
    F.IsRainbowEmbed H χ f ↔
      F.IsEmbed H f ∧ ∀ e₁ ∈ F.edges, ∀ e₂ ∈ F.edges, χ (e₁.image f) = χ (e₂.image f) →
        e₁ = e₂ := by
  refine ⟨fun ⟨hemb, hinj⟩ ↦ ⟨hemb, fun e₁ he₁ e₂ he₂ hcol ↦ ?_⟩,
    fun ⟨hemb, hall⟩ ↦ ⟨hemb, ?_⟩⟩
  · have himg : e₁.image f = e₂.image f :=
      hinj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he₁))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he₂)) hcol
    exact Finset.image_injective (isEmbed_iff.mp hemb).1 himg
  · intro s₁ hs₁ s₂ hs₂ hcol
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₁) with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₂) with ⟨e₂, he₂, rfl⟩
    rw [hall e₁ he₁ e₂ he₂ hcol]

/-- A rainbow embedding is in particular an embedding. -/
lemma IsRainbowEmbed.isEmbed {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {χ : Finset V → α} {f : U → V} (hf : F.IsRainbowEmbed H χ f) : F.IsEmbed H f :=
  hf.1

/-- Passing to a superhypergraph preserves rainbow embeddings. -/
lemma IsRainbowEmbed.mono_right {F : UniformHypergraph r U} {H H' : UniformHypergraph r V}
    {χ : Finset V → α} {f : U → V} (hf : F.IsRainbowEmbed H χ f) (hH : H.edges ⊆ H'.edges) :
    F.IsRainbowEmbed H' χ f :=
  ⟨isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf.1).1, (isEmbed_iff.mp hf.1).2.mono_right hH⟩, hf.2⟩

/-- Passing to a subhypergraph of the pattern preserves rainbow embeddings. -/
lemma IsRainbowEmbed.mono_left {F' F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {χ : Finset V → α} {f : U → V} (hf : F.IsRainbowEmbed H χ f) (hF : F'.edges ⊆ F.edges) :
    F'.IsRainbowEmbed H χ f := by
  refine ⟨isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf.1).1, (isEmbed_iff.mp hf.1).2.mono_left hF⟩, ?_⟩
  exact hf.2.mono (Finset.coe_subset.mpr (Finset.image_subset_image hF))

/-- Postcomposing the coloring with an injective color map preserves rainbow embeddings. -/
lemma IsRainbowEmbed.compRight_of_injective {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} {χ : Finset V → α} {f : U → V}
    (hf : F.IsRainbowEmbed H χ f) {φ : α → β} (hφ : Function.Injective φ) :
    F.IsRainbowEmbed H (φ ∘ χ) f :=
  ⟨hf.1, fun _ hs₁ _ hs₂ hcol ↦ hf.2 hs₁ hs₂ (hφ hcol)⟩

/-- `H` contains a **rainbow copy** of `F` under `χ` if there exists a rainbow embedding of `F`
into `H`. -/
def HasRainbowCopy (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    (χ : Finset V → α) : Prop :=
  ∃ f : U → V, F.IsRainbowEmbed H χ f

/-- Definitional unfolding of `F.HasRainbowCopy H χ`. -/
lemma hasRainbowCopy_def (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    (χ : Finset V → α) :
    F.HasRainbowCopy H χ = ∃ f : U → V, F.IsRainbowEmbed H χ f := by
  rfl

/-- Characterization of `F.HasRainbowCopy H χ`. -/
@[simp, grind =]
lemma hasRainbowCopy_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {χ : Finset V → α} :
    F.HasRainbowCopy H χ ↔ ∃ f : U → V, F.IsRainbowEmbed H χ f :=
  Iff.rfl

/-- A rainbow embedding witnesses a rainbow copy. -/
lemma IsRainbowEmbed.hasRainbowCopy {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {χ : Finset V → α} {f : U → V} (hf : F.IsRainbowEmbed H χ f) :
    F.HasRainbowCopy H χ :=
  ⟨f, hf⟩

/-- Existence of a rainbow copy implies existence of an embedding. -/
lemma HasRainbowCopy.embeds {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {χ : Finset V → α} (h : F.HasRainbowCopy H χ) : F.Embeds H := by
  rcases h with ⟨f, hf⟩
  exact hf.isEmbed.embeds

/-- Passing to a superhypergraph preserves existence of a rainbow copy. -/
lemma HasRainbowCopy.mono_right {F : UniformHypergraph r U} {H H' : UniformHypergraph r V}
    {χ : Finset V → α} (h : F.HasRainbowCopy H χ) (hH : H.edges ⊆ H'.edges) :
    F.HasRainbowCopy H' χ := by
  rcases h with ⟨f, hf⟩
  exact ⟨f, hf.mono_right hH⟩

/-- Passing to a subhypergraph of the pattern preserves existence of a rainbow copy. -/
lemma HasRainbowCopy.mono_left {F' F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {χ : Finset V → α} (h : F.HasRainbowCopy H χ) (hF : F'.edges ⊆ F.edges) :
    F'.HasRainbowCopy H χ := by
  rcases h with ⟨f, hf⟩
  exact ⟨f, hf.mono_left hF⟩

end Rainbow

/-! ### Anti-Ramsey predicate and anti-Ramsey number -/

section AntiRamseyNumber

/-- `m` is an **anti-Ramsey color count** for `F` on `n` vertices if `1 ≤ m` and every surjective
`m`-coloring `χ : ↥(complete r (Fin n)).edges → Fin m` admits an embedding `f : U → Fin n` of `F`
into `complete r (Fin n)` assigning distinct colors to distinct edges of `F`. -/
def IsAntiRamseyNumber {r : ℕ} (n : ℕ) {U : Type*}
    (F : UniformHypergraph r U) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ χ : ↥(complete r (Fin n)).edges → Fin m, Function.Surjective χ →
    ∃ f : U → Fin n, ∃ hf : F.IsEmbed (complete r (Fin n)) f,
      ∀ e₁ (he₁ : e₁ ∈ F.edges), ∀ e₂ (he₂ : e₂ ∈ F.edges),
        χ ⟨e₁.image f, (isHom_iff.mp (isEmbed_iff.mp hf).2) e₁ he₁⟩ =
        χ ⟨e₂.image f, (isHom_iff.mp (isEmbed_iff.mp hf).2) e₂ he₂⟩ → e₁ = e₂

/-- Definitional unfolding of `IsAntiRamseyNumber n F m`. -/
lemma isAntiRamseyNumber_def {r : ℕ} (n : ℕ) {U : Type*}
    (F : UniformHypergraph r U) (m : ℕ) :
    IsAntiRamseyNumber n F m =
      (1 ≤ m ∧ ∀ χ : ↥(complete r (Fin n)).edges → Fin m, Function.Surjective χ →
        ∃ f : U → Fin n, ∃ hf : F.IsEmbed (complete r (Fin n)) f,
          ∀ e₁ (he₁ : e₁ ∈ F.edges), ∀ e₂ (he₂ : e₂ ∈ F.edges),
            χ ⟨e₁.image f, (isHom_iff.mp (isEmbed_iff.mp hf).2) e₁ he₁⟩ =
            χ ⟨e₂.image f, (isHom_iff.mp (isEmbed_iff.mp hf).2) e₂ he₂⟩ → e₁ = e₂) := by
  rfl

/-- Characterization of `IsAntiRamseyNumber n F m`. -/
@[simp, grind =]
lemma isAntiRamseyNumber_iff {r n m : ℕ} {U : Type*}
    {F : UniformHypergraph r U} :
    IsAntiRamseyNumber n F m ↔
      1 ≤ m ∧ ∀ χ : ↥(complete r (Fin n)).edges → Fin m, Function.Surjective χ →
        ∃ f : U → Fin n, ∃ hf : F.IsEmbed (complete r (Fin n)) f,
          ∀ e₁ (he₁ : e₁ ∈ F.edges), ∀ e₂ (he₂ : e₂ ∈ F.edges),
            χ ⟨e₁.image f, (isHom_iff.mp (isEmbed_iff.mp hf).2) e₁ he₁⟩ =
            χ ⟨e₂.image f, (isHom_iff.mp (isEmbed_iff.mp hf).2) e₂ he₂⟩ → e₁ = e₂ :=
  Iff.rfl

/-- Characterization of `IsAntiRamseyNumber` via `HasRainbowCopy` for the `Option`-extended
edge coloring on `Finset (Fin n)`. -/
theorem isAntiRamseyNumber_iff_hasRainbowCopy {r n m : ℕ} {U : Type*}
    {F : UniformHypergraph r U} :
    IsAntiRamseyNumber n F m ↔
      1 ≤ m ∧ ∀ χ : ↥(complete r (Fin n)).edges → Fin m, Function.Surjective χ →
        F.HasRainbowCopy (complete r (Fin n))
          (fun e ↦ if h : e ∈ (complete r (Fin n)).edges then some (χ ⟨e, h⟩) else none) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun χ _ ↦ ?_
  constructor
  · rintro ⟨f, hf, hcol⟩
    refine ⟨f, isRainbowEmbed_iff_forall.mpr ⟨hf, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩⟩
    have h1 : e₁.image f ∈ (complete r (Fin n)).edges :=
      (isHom_iff.mp (isEmbed_iff.mp hf).2) e₁ he₁
    have h2 : e₂.image f ∈ (complete r (Fin n)).edges :=
      (isHom_iff.mp (isEmbed_iff.mp hf).2) e₂ he₂
    simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at heq
    exact hcol e₁ he₁ e₂ he₂ heq
  · rintro ⟨f, hrb⟩
    rcases isRainbowEmbed_iff_forall.mp hrb with ⟨hf, hcol⟩
    refine ⟨f, hf, fun e₁ he₁ e₂ he₂ heq ↦ hcol e₁ he₁ e₂ he₂ ?_⟩
    have h1 : e₁.image f ∈ (complete r (Fin n)).edges :=
      (isHom_iff.mp (isEmbed_iff.mp hf).2) e₁ he₁
    have h2 : e₂.image f ∈ (complete r (Fin n)).edges :=
      (isHom_iff.mp (isEmbed_iff.mp hf).2) e₂ he₂
    simp [h1, h2, heq]

/-- Increasing the number of colors preserves `IsAntiRamseyNumber`. -/
theorem IsAntiRamseyNumber.mono {r n m₁ m₂ : ℕ} {U : Type*}
    {F : UniformHypergraph r U} (h : IsAntiRamseyNumber n F m₁) (hm : m₁ ≤ m₂) :
    IsAntiRamseyNumber n F m₂ := by
  rcases h with ⟨hm₁, hall⟩
  refine ⟨hm₁.trans hm, fun χ hχ ↦ ?_⟩
  let π : Fin m₂ → Fin m₁ := fun i ↦ if hi : i.1 < m₁ then ⟨i.1, hi⟩ else ⟨0, hm₁⟩
  have hπ : Function.Surjective π := fun j ↦ by
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 hm⟩, ?_⟩
    simp [π, j.2]
  rcases hall (π ∘ χ) (hπ.comp hχ) with ⟨f, hf, hcol⟩
  refine ⟨f, hf, fun e₁ he₁ e₂ he₂ heq ↦ hcol e₁ he₁ e₂ he₂ ?_⟩
  simp only [Function.comp_apply, heq]

/-- The **anti-Ramsey number** $\mathrm{ar}(n, F)$ of an `r`-uniform hypergraph `F` on `n`
vertices: the minimum positive integer `m` such that every surjective `m`-coloring of the edges
of `complete r (Fin n)` contains a rainbow copy of `F`. -/
noncomputable def antiRamseyNumber (r n : ℕ) {U : Type*}
    (F : UniformHypergraph r U) : ℕ :=
  sInf {m : ℕ | IsAntiRamseyNumber n F m}

/-- Definitional unfolding of `antiRamseyNumber r n F`. -/
lemma antiRamseyNumber_def (r n : ℕ) {U : Type*}
    (F : UniformHypergraph r U) :
    antiRamseyNumber r n F = sInf {m : ℕ | IsAntiRamseyNumber n F m} := by
  rfl

/-- **Upper bound $\mathrm{ar}(n, F) \le \mathrm{ex}(n, F) + 1$**: any surjective coloring of the
complete `r`-uniform hypergraph on `Fin n` with `singleTuranNumber F n + 1` colors contains a
rainbow copy of `F`. -/
theorem isAntiRamseyNumber_singleTuranNumber_add_one (r n : ℕ) {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) :
    IsAntiRamseyNumber n F (singleTuranNumber F n + 1) := by
  refine ⟨Nat.le_add_left 1 _, fun χ hχ ↦ ?_⟩
  let m := singleTuranNumber F n + 1
  let g : Fin m → ↥(complete r (Fin n)).edges := Function.surjInv hχ
  have hg_right : ∀ i : Fin m, χ (g i) = i := Function.rightInverse_surjInv hχ
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ by
    rw [← hg_right i₁, ← hg_right i₂, h]
  let H : UniformHypergraph r (Fin n) :=
    ⟨Finset.univ.image (fun i : Fin m ↦ (g i).1), fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact (complete r (Fin n)).edge_card _ (g i).2⟩
  have hH_card : #H.edges = m := by
    change #(Finset.univ.image (Subtype.val ∘ g)) = m
    rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp hg_inj), Finset.card_univ,
      Fintype.card_fin]
  have hF_emb_H : F.Embeds H := by
    by_contra hnot
    have hle := card_edges_le_singleTuranNumber (F := F) (H := H) hnot
    omega
  rcases embeds_iff.mp hF_emb_H with ⟨f, hf⟩
  have hH_sub : H.edges ⊆ (complete r (Fin n)).edges := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact (g i).2
  have hf_comp : F.IsEmbed (complete r (Fin n)) f :=
    isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf).1, (isEmbed_iff.mp hf).2.mono_right hH_sub⟩
  refine ⟨f, hf_comp, fun e₁ he₁ e₂ he₂ hcol ↦ ?_⟩
  rcases Finset.mem_image.mp ((isHom_iff.mp (isEmbed_iff.mp hf).2) e₁ he₁) with ⟨i₁, _, hi₁⟩
  rcases Finset.mem_image.mp ((isHom_iff.mp (isEmbed_iff.mp hf).2) e₂ he₂) with ⟨i₂, _, hi₂⟩
  have hg₁ : g i₁ = ⟨e₁.image f, (isHom_iff.mp (isEmbed_iff.mp hf_comp).2) e₁ he₁⟩ :=
    Subtype.ext hi₁
  have hg₂ : g i₂ = ⟨e₂.image f, (isHom_iff.mp (isEmbed_iff.mp hf_comp).2) e₂ he₂⟩ :=
    Subtype.ext hi₂
  have hi_eq : i₁ = i₂ := by
    rw [← hg_right i₁, ← hg_right i₂, hg₁, hg₂, hcol]
  have himg : e₁.image f = e₂.image f := by
    rw [← hi₁, ← hi₂, hi_eq]
  exact Finset.image_injective (isEmbed_iff.mp hf).1 himg

/-- The set of anti-Ramsey color counts is always nonempty. -/
lemma antiRamseySet_nonempty (r n : ℕ) {U : Type*} [Finite U]
    (F : UniformHypergraph r U) :
    {m : ℕ | IsAntiRamseyNumber n F m}.Nonempty := by
  have := Fintype.ofFinite U
  exact ⟨singleTuranNumber F n + 1, isAntiRamseyNumber_singleTuranNumber_add_one r n F⟩

/-- If `IsAntiRamseyNumber n F m`, then `antiRamseyNumber r n F ≤ m`. -/
theorem antiRamseyNumber_le_of_isAntiRamseyNumber {r n m : ℕ} {U : Type*}
    {F : UniformHypergraph r U} (h : IsAntiRamseyNumber n F m) :
    antiRamseyNumber r n F ≤ m :=
  Nat.sInf_le h

/-- **Upper bound $\mathrm{ar}(n, F) \le \mathrm{ex}(n, F) + 1$**. -/
theorem antiRamseyNumber_le_singleTuranNumber_add_one (r n : ℕ) {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) :
    antiRamseyNumber r n F ≤ singleTuranNumber F n + 1 :=
  antiRamseyNumber_le_of_isAntiRamseyNumber (isAntiRamseyNumber_singleTuranNumber_add_one r n F)

/-- `antiRamseyNumber r n F` itself satisfies `IsAntiRamseyNumber`. -/
theorem isAntiRamseyNumber_antiRamseyNumber (r n : ℕ) {U : Type*} [Finite U]
    (F : UniformHypergraph r U) :
    IsAntiRamseyNumber n F (antiRamseyNumber r n F) :=
  Nat.sInf_mem (antiRamseySet_nonempty r n F)

/-- `antiRamseyNumber r n F` is always at least `1`. -/
theorem one_le_antiRamseyNumber (r n : ℕ) {U : Type*} [Finite U]
    (F : UniformHypergraph r U) :
    1 ≤ antiRamseyNumber r n F :=
  (isAntiRamseyNumber_antiRamseyNumber r n F).1

/-- Equivalence characterization of `antiRamseyNumber r n F ≤ m`. -/
theorem antiRamseyNumber_le_iff {r n m : ℕ} {U : Type*} [Finite U]
    {F : UniformHypergraph r U} :
    antiRamseyNumber r n F ≤ m ↔ IsAntiRamseyNumber n F m :=
  ⟨fun h ↦ (isAntiRamseyNumber_antiRamseyNumber r n F).mono h,
    antiRamseyNumber_le_of_isAntiRamseyNumber⟩

/-- Equivalence characterization of `m < antiRamseyNumber r n F`. -/
theorem lt_antiRamseyNumber_iff {r n m : ℕ} {U : Type*} [Finite U]
    {F : UniformHypergraph r U} :
    m < antiRamseyNumber r n F ↔ ¬ IsAntiRamseyNumber n F m := by
  rw [← not_le, antiRamseyNumber_le_iff]

end AntiRamseyNumber

/-! ### Single-edge deletion family and lower bound -/

section EraseEdgeFamily

variable {r : ℕ} {U : Type*}

/-- The edge set of `F.eraseEdge e` is `F.edges.erase e`. -/
@[simp, grind =]
lemma edges_eraseEdge [DecidableEq U] (F : UniformHypergraph r U) (e : Finset U) :
    (F.eraseEdge e).edges = F.edges.erase e := by
  ext f
  simp

/-- `F.eraseEdge e` embeds into `F` via the identity vertex map. -/
lemma eraseEdge_isEmbed_self [DecidableEq U] (F : UniformHypergraph r U) (e : Finset U) :
    (F.eraseEdge e).IsEmbed F id :=
  isEmbed_iff.mpr ⟨Function.injective_id,
    (isHom_id F).mono_left (edges_eraseEdge_subset F e)⟩

/-- `F.eraseEdge e` embeds into `F`. -/
lemma eraseEdge_embeds_self [DecidableEq U] (F : UniformHypergraph r U) (e : Finset U) :
    (F.eraseEdge e).Embeds F :=
  (F.eraseEdge_isEmbed_self e).embeds

/-- The **single-edge deletion forbidden family** $\{F \setminus e : e \in E(F)\}$ represented
on `Fin (Fintype.card U)` via `Fintype.equivFin U`. -/
def eraseEdgeFamily [Fintype U] (F : UniformHypergraph r U) :
    Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  { G | ∃ e ∈ F.edges, G = ⟨Fintype.card U, (F.eraseEdge e).mapEquiv (Fintype.equivFin U)⟩ }

/-- Definitional unfolding of `eraseEdgeFamily F`. -/
lemma eraseEdgeFamily_def [Fintype U] (F : UniformHypergraph r U) :
    eraseEdgeFamily F =
      { G | ∃ e ∈ F.edges, G =
        ⟨Fintype.card U, (F.eraseEdge e).mapEquiv (Fintype.equivFin U)⟩ } := by
  rfl

/-- Membership characterization for `eraseEdgeFamily F`. -/
@[simp, grind =]
lemma mem_eraseEdgeFamily_iff [Fintype U] {F : UniformHypergraph r U}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} :
    G ∈ eraseEdgeFamily F ↔
      ∃ e ∈ F.edges, G = ⟨Fintype.card U, (F.eraseEdge e).mapEquiv (Fintype.equivFin U)⟩ :=
  Iff.rfl

/-- A hypergraph `H` is `(eraseEdgeFamily F)`-free iff no single-edge deletion `F.eraseEdge e`
(`e ∈ F.edges`) embeds into `H`. -/
theorem isFree_eraseEdgeFamily_iff [Fintype U] {W : Type*} [DecidableEq W]
    {F : UniformHypergraph r U} {H : UniformHypergraph r W} :
    H.IsFree (eraseEdgeFamily F) ↔ ∀ e ∈ F.edges, ¬ (F.eraseEdge e).Embeds H := by
  classical
  rw [isFree_iff]
  constructor
  · intro hfree e he hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    let φ := Fintype.equivFin U
    have hiso := ((F.eraseEdge e).isoMapEquiv φ).symm.isInducedEmbed.isEmbed
    exact hfree ⟨Fintype.card U, (F.eraseEdge e).mapEquiv φ⟩ ⟨e, he, rfl⟩
      (hf.comp hiso).embeds
  · intro hnot G hG hemb
    rcases hG with ⟨e, he, rfl⟩
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    let φ := Fintype.equivFin U
    have hiso := ((F.eraseEdge e).isoMapEquiv φ).isInducedEmbed.isEmbed
    exact hnot e he (hf.comp hiso).embeds

/-- If `2 ≤ #F.edges`, the empty hypergraph is `(eraseEdgeFamily F)`-free. -/
lemma isFree_empty_eraseEdgeFamily_of_two_le_card_edges [Fintype U]
    {F : UniformHypergraph r U} (hF : 2 ≤ #F.edges) (n : ℕ) :
    (empty r (Fin n)).IsFree (eraseEdgeFamily F) := by
  classical
  rw [isFree_eraseEdgeFamily_iff]
  intro e he hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hempty : (F.eraseEdge e).edges = ∅ := isHom_empty_right_iff.mp (isEmbed_iff.mp hf).2
  have hcard := card_edges_eraseEdge_of_mem he
  rw [hempty, Finset.card_empty] at hcard
  omega

/-- **Lower bound $\mathrm{ex}(n, \{F \setminus e : e \in F\}) + 2 \le \mathrm{ar}(n, F)$**:
whenever `F` has at least two edges and `Fintype.card U ≤ n`, every `(eraseEdgeFamily F)`-free
hypergraph on `Fin n` can be extended by one outside edge to produce a surjective coloring with
`turanNumber r (eraseEdgeFamily F) n + 1` colors avoiding rainbow copies of `F`. -/
theorem turanNumber_eraseEdgeFamily_add_two_le_antiRamseyNumber {r n : ℕ} {U : Type*}
    [Fintype U] {F : UniformHypergraph r U}
    (hF : 2 ≤ #F.edges) (hUn : Fintype.card U ≤ n) :
    turanNumber r (eraseEdgeFamily F) n + 2 ≤ antiRamseyNumber r n F := by
  classical
  let M := turanNumber r (eraseEdgeFamily F) n
  suffices hlt : M + 1 < antiRamseyNumber r n F by omega
  rw [lt_antiRamseyNumber_iff]
  intro hAR
  rcases exists_isFree_card_edges_eq_turanNumber
    (isFree_empty_eraseEdgeFamily_of_two_le_card_edges hF n) with ⟨H, hH_free, hH_card⟩
  have hH_sub : H.edges ⊆ (complete r (Fin n)).edges :=
    fun e he ↦ mem_edges_complete.mpr (H.edge_card e he)
  have hF_emb_comp : F.Embeds (complete r (Fin n)) := by
    let f₀ : U → Fin n := fun u ↦ Fin.castLE hUn (Fintype.equivFin U u)
    have hf₀ : Function.Injective f₀ :=
      (Fin.castLE_injective hUn).comp (Fintype.equivFin U).injective
    exact (isEmbed_iff.mpr ⟨hf₀, isHom_complete_right_of_injective hf₀⟩).embeds
  have hnot_F_H : ¬ F.Embeds H := by
    intro hFH
    rcases Finset.card_pos.mp (by omega : 0 < #F.edges) with ⟨e, he⟩
    rcases embeds_iff.mp hFH with ⟨f, hf⟩
    exact (isFree_eraseEdgeFamily_iff.mp hH_free e he) (hf.comp (F.eraseEdge_isEmbed_self e)).embeds
  have hex_outside : ∃ e₀ ∈ (complete r (Fin n)).edges, e₀ ∉ H.edges := by
    by_contra hall
    push Not at hall
    have heq : H = complete r (Fin n) := by
      ext e
      exact ⟨fun h ↦ hH_sub h, hall e⟩
    rw [heq] at hnot_F_H
    exact hnot_F_H hF_emb_comp
  rcases hex_outside with ⟨e₀, he₀_comp, he₀_not_H⟩
  let E := ↥(complete r (Fin n)).edges
  let EH : Finset E := (complete r (Fin n)).edges.attach.filter fun e : E ↦ e.1 ∈ H.edges
  have hEH_img : EH.image Subtype.val = H.edges := by
    ext s
    simp only [EH, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Subtype.exists, exists_prop]
    exact ⟨fun ⟨_, _, hsH, hseq⟩ ↦ hseq ▸ hsH, fun hsH ↦ ⟨s, hH_sub hsH, hsH, rfl⟩⟩
  have hEH_card : #EH = M := by
    rw [← Finset.card_image_of_injective EH Subtype.val_injective, hEH_img, hH_card]
  let φ : EH ≃ Fin M := Fintype.equivFinOfCardEq (by simpa using hEH_card)
  let χ : E → Fin (M + 1) := fun e ↦ if h : e ∈ EH then (φ ⟨e, h⟩).castSucc else Fin.last M
  have hχ_surj : Function.Surjective χ := fun k ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · refine ⟨⟨e₀, he₀_comp⟩, ?_⟩
      have hnot : (⟨e₀, he₀_comp⟩ : E) ∉ EH := by simp [EH, he₀_not_H]
      simp [χ, hnot]
    · let x := φ.symm i
      refine ⟨x.1, ?_⟩
      simp [χ, x.2, x]
  rcases hAR.2 χ hχ_surj with ⟨f, hf, hcol⟩
  have hlast_iff : ∀ e (he : e ∈ F.edges),
      χ ⟨e.image f, (isHom_iff.mp (isEmbed_iff.mp hf).2) e he⟩ = Fin.last M ↔
        e.image f ∉ H.edges := by
    intro e he
    let ef : E := ⟨e.image f, (isHom_iff.mp (isEmbed_iff.mp hf).2) e he⟩
    have hef_mem : ef ∈ EH ↔ e.image f ∈ H.edges :=
      ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩⟩
    by_cases h : ef ∈ EH
    · simp [χ, ef, h, hef_mem.mp h, Fin.castSucc_ne_last]
    · simp [χ, ef, h, mt hef_mem.mpr h]
  by_cases hex_out : ∃ e₁ ∈ F.edges, e₁.image f ∉ H.edges
  · rcases hex_out with ⟨e₁, he₁, he₁_out⟩
    have hemb₁ : (F.eraseEdge e₁).IsEmbed H f := by
      refine isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf).1, isHom_iff.mpr fun e he ↦ ?_⟩
      rcases mem_eraseEdge_edges_iff.mp he with ⟨hne, heF⟩
      by_contra hnotH
      have hc1 := (hlast_iff e heF).mpr hnotH
      have hc2 := (hlast_iff e₁ he₁).mpr he₁_out
      exact hne (hcol e heF e₁ he₁ (hc1.trans hc2.symm))
    exact (isFree_eraseEdgeFamily_iff.mp hH_free e₁ he₁) hemb₁.embeds
  · push Not at hex_out
    rcases Finset.card_pos.mp (by omega : 0 < #F.edges) with ⟨e₁, he₁⟩
    have hemb₁ : (F.eraseEdge e₁).IsEmbed H f :=
      isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf).1,
        isHom_iff.mpr fun e he ↦ hex_out e (edges_eraseEdge_subset F e₁ he)⟩
    exact (isFree_eraseEdgeFamily_iff.mp hH_free e₁ he₁) hemb₁.embeds

end EraseEdgeFamily

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The two-edge `3`-uniform hypergraph `{{0, 1, 2}, {0, 1, 3}}` on `Fin 4`. -/
def twoEdgeThreeGraphFin4 : UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}}
  edge_card := by decide

/-- The edge count of `twoEdgeThreeGraphFin4` is `2`. -/
lemma card_edges_twoEdgeThreeGraphFin4 : #twoEdgeThreeGraphFin4.edges = 2 := by
  decide

private lemma two_le_card_inter_of_three_fin4 {e₁ e₂ : Finset (Fin 4)}
    (h₁ : #e₁ = 3) (h₂ : #e₂ = 3) : 2 ≤ #(e₁ ∩ e₂) := by
  have hunion : #(e₁ ∪ e₂) ≤ 4 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hadd := Finset.card_union_add_card_inter e₁ e₂
  omega

private lemma exists_three_fin4_bij {e : Finset (Fin 4)} (he : #e = 3) :
    ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ ({0, 1, 3} : Finset (Fin 4)).image f = e := by
  rcases Finset.card_eq_three.mp he with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hcompl : #(Finset.univ \ ({a, b, c} : Finset (Fin 4))) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h3 : #({a, b, c} : Finset (Fin 4)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    omega
  rcases Finset.card_eq_one.mp hcompl with ⟨w, hw⟩
  have hw_not : w ∉ ({a, b, c} : Finset (Fin 4)) := by
    have : w ∈ Finset.univ \ ({a, b, c} : Finset (Fin 4)) := by simp [hw]
    exact (Finset.mem_sdiff.mp this).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
  let f : Fin 4 → Fin 4 := ![a, b, w, c]
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, Ne.symm hab, Ne.symm hac, Ne.symm hbc, hw_not.1, hw_not.2.1,
        hw_not.2.2, Ne.symm hw_not.1, Ne.symm hw_not.2.1, Ne.symm hw_not.2.2]
  · ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, f]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩

private lemma exists_two_three_fin4_bij {e₁ e₂ : Finset (Fin 4)}
    (h₁ : #e₁ = 3) (h₂ : #e₂ = 3) (hne : e₁ ≠ e₂) :
    ∃ f : Fin 4 → Fin 4, Function.Injective f ∧
      ({0, 1, 2} : Finset (Fin 4)).image f = e₁ ∧
      ({0, 1, 3} : Finset (Fin 4)).image f = e₂ := by
  have hinter_ge := two_le_card_inter_of_three_fin4 h₁ h₂
  have hinter_le : #(e₁ ∩ e₂) ≤ 2 := by
    by_contra hgt
    have heq3 : #(e₁ ∩ e₂) = 3 :=
      le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans_eq h₁) (by omega)
    have heq₁ : e₁ ∩ e₂ = e₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq₂ : e₁ ∩ e₂ = e₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq₁.symm.trans heq₂)
  have hinter_eq : #(e₁ ∩ e₂) = 2 := le_antisymm hinter_le hinter_ge
  have hsdiff₁ : #(e₁ \ e₂) = 1 := by
    have := Finset.card_sdiff_add_card_inter e₁ e₂; omega
  have hsdiff₂ : #(e₂ \ e₁) = 1 := by
    have := Finset.card_sdiff_add_card_inter e₂ e₁
    rw [Finset.inter_comm] at this; omega
  rcases Finset.card_eq_two.mp hinter_eq with ⟨a, b, hab, hab_eq⟩
  rcases Finset.card_eq_one.mp hsdiff₁ with ⟨c, hc_eq⟩
  rcases Finset.card_eq_one.mp hsdiff₂ with ⟨d, hd_eq⟩
  have ha_mem : a ∈ e₁ ∩ e₂ := by simp [hab_eq]
  have hb_mem : b ∈ e₁ ∩ e₂ := by simp [hab_eq]
  have hc_mem : c ∈ e₁ \ e₂ := by simp [hc_eq]
  have hd_mem : d ∈ e₂ \ e₁ := by simp [hd_eq]
  have hac : a ≠ c := fun h ↦ (Finset.mem_sdiff.mp hc_mem).2 (h ▸ (Finset.mem_inter.mp ha_mem).2)
  have hbc : b ≠ c := fun h ↦ (Finset.mem_sdiff.mp hc_mem).2 (h ▸ (Finset.mem_inter.mp hb_mem).2)
  have had : a ≠ d := fun h ↦ (Finset.mem_sdiff.mp hd_mem).2 (h ▸ (Finset.mem_inter.mp ha_mem).1)
  have hbd : b ≠ d := fun h ↦ (Finset.mem_sdiff.mp hd_mem).2 (h ▸ (Finset.mem_inter.mp hb_mem).1)
  have hcd : c ≠ d := fun h ↦ (Finset.mem_sdiff.mp hc_mem).2 (h ▸ (Finset.mem_sdiff.mp hd_mem).1)
  let f : Fin 4 → Fin 4 := ![a, b, c, d]
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [f, Ne.symm hab, Ne.symm hac, Ne.symm hbc,
        Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  have he₁_eq : e₁ = {a, b, c} := by
    have hunion : e₁ \ e₂ ∪ e₁ ∩ e₂ = e₁ := Finset.sdiff_union_inter e₁ e₂
    rw [hc_eq, hab_eq] at hunion
    ext x; rw [← hunion]; simp [or_comm]
  have he₂_eq : e₂ = {a, b, d} := by
    have hunion : e₂ \ e₁ ∪ e₂ ∩ e₁ = e₂ := Finset.sdiff_union_inter e₂ e₁
    rw [Finset.inter_comm, hd_eq, hab_eq] at hunion
    ext x; rw [← hunion]; simp [or_comm]
  refine ⟨f, hinj, ?_, ?_⟩
  · rw [he₁_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, f]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨2, Or.inr (Or.inr rfl), rfl⟩
  · rw [he₂_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, f]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩

/-- For `twoEdgeThreeGraphFin4`, deleting an edge leaves a single `3`-edge, so the Turán number
on `4` vertices is `0`. -/
theorem turanNumber_eraseEdgeFamily_twoEdgeThreeGraphFin4 :
    turanNumber 3 (eraseEdgeFamily twoEdgeThreeGraphFin4) 4 = 0 := by
  rw [turanNumber_def]
  refine le_antisymm (Finset.sup_le fun H hH ↦ ?_) (Nat.zero_le _)
  have hfree := isFree_eraseEdgeFamily_iff.mp (mem_freeHypergraphs_iff.mp hH)
  have he_mem : ({0, 1, 2} : Finset (Fin 4)) ∈ twoEdgeThreeGraphFin4.edges := by decide
  have hnot := hfree {0, 1, 2} he_mem
  have hempty : H.edges = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, heH⟩
    rcases exists_three_fin4_bij (H.edge_card e heH) with ⟨f, hinj, himg⟩
    apply hnot
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun s hs ↦ ?_⟩⟩
    have hs_eq : s = {0, 1, 3} := by
      simp only [edges_eraseEdge, twoEdgeThreeGraphFin4, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton] at hs
      exact hs.2.resolve_left hs.1
    rw [hs_eq, himg]
    exact heH
  simp [hempty]

/-- The single-hypergraph Turán number of `twoEdgeThreeGraphFin4` on `4` vertices is `1`. -/
theorem singleTuranNumber_twoEdgeThreeGraphFin4 :
    singleTuranNumber twoEdgeThreeGraphFin4 4 = 1 := by
  apply le_antisymm
  · rw [singleTuranNumber_def, turanNumber_def]
    refine Finset.sup_le fun H hH ↦ ?_
    have hnot : ¬ twoEdgeThreeGraphFin4.Embeds H :=
      isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hH)
    by_contra hgt
    rcases Finset.one_lt_card.mp (by omega : 1 < #H.edges) with ⟨e₁, he₁, e₂, he₂, hne⟩
    rcases exists_two_three_fin4_bij (H.edge_card e₁ he₁) (H.edge_card e₂ he₂) hne with
      ⟨f, hinj, himg₁, himg₂⟩
    apply hnot
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun s hs ↦ ?_⟩⟩
    have hs_cases : s = {0, 1, 2} ∨ s = {0, 1, 3} := by
      simpa [twoEdgeThreeGraphFin4] using hs
    rcases hs_cases with rfl | rfl
    · rwa [himg₁]
    · rwa [himg₂]
  · let H₁ : UniformHypergraph 3 (Fin 4) := ⟨{{0, 1, 2}}, by decide⟩
    have hnot : ¬ twoEdgeThreeGraphFin4.Embeds H₁ := by
      intro hemb
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have h1 : ({0, 1, 2} : Finset (Fin 4)).image f ∈ H₁.edges :=
        (isHom_iff.mp (isEmbed_iff.mp hf).2) {0, 1, 2} (by decide)
      have h2 : ({0, 1, 3} : Finset (Fin 4)).image f ∈ H₁.edges :=
        (isHom_iff.mp (isEmbed_iff.mp hf).2) {0, 1, 3} (by decide)
      have heq1 : ({0, 1, 2} : Finset (Fin 4)).image f = {0, 1, 2} := by
        simpa [H₁] using h1
      have heq2 : ({0, 1, 3} : Finset (Fin 4)).image f = {0, 1, 2} := by
        simpa [H₁] using h2
      have hset : ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 3} :=
        Finset.image_injective (isEmbed_iff.mp hf).1 (heq1.trans heq2.symm)
      revert hset
      decide
    simpa [H₁] using card_edges_le_singleTuranNumber (F := twoEdgeThreeGraphFin4) (H := H₁) hnot

/-- Exact anti-Ramsey number $\mathrm{ar}(4, F) = 2$ for `twoEdgeThreeGraphFin4`, showing that the
lower bound $\mathrm{ex}(n, \{F \setminus e\}) + 2$ is sharp and `1` is not anti-Ramsey. -/
theorem antiRamseyNumber_twoEdgeThreeGraphFin4 :
    antiRamseyNumber 3 4 twoEdgeThreeGraphFin4 = 2 ∧
      ¬ IsAntiRamseyNumber 4 twoEdgeThreeGraphFin4 1 := by
  have hlo : 2 ≤ antiRamseyNumber 3 4 twoEdgeThreeGraphFin4 := by
    have h := turanNumber_eraseEdgeFamily_add_two_le_antiRamseyNumber
      (r := 3) (n := 4) (F := twoEdgeThreeGraphFin4) (by decide) (by simp)
    rw [turanNumber_eraseEdgeFamily_twoEdgeThreeGraphFin4] at h
    exact h
  have hhi : antiRamseyNumber 3 4 twoEdgeThreeGraphFin4 ≤ 2 := by
    have h := antiRamseyNumber_le_singleTuranNumber_add_one 3 4 twoEdgeThreeGraphFin4
    rw [singleTuranNumber_twoEdgeThreeGraphFin4] at h
    exact h
  have heq : antiRamseyNumber 3 4 twoEdgeThreeGraphFin4 = 2 := le_antisymm hhi hlo
  refine ⟨heq, ?_⟩
  rw [← lt_antiRamseyNumber_iff, heq]
  omega

end Witnesses

end TauCeti.UniformHypergraph
