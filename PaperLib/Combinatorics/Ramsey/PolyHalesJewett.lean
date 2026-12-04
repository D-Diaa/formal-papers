module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Density Polynomial Hales--Jewett Conjecture and Sperner Base Case

Canonical formulation of the **Density Polynomial Hales--Jewett conjecture** (`DPHJ`,
Bergelson 1996, *Ergodic Ramsey theory — An Update*, p. 56) as an open `Prop` predicate under
standard Lean axioms, together with its restriction to the Furstenberg--Katznelson Density
Hales--Jewett statement (`D = 1`), unconditional parameter-monotonicity and equivalence APIs,
sharpness counterexamples showing why `1 ≤ D` and `0 < δ` cannot be dropped, and an unconditional
proof of the `(q = 1, D = 1)` base case via Sperner's antichain theorem and central binomial
estimates.

## Main declarations

- `Combinatorics.polyCubePower`: the Cartesian power $\gamma^D \subseteq (\mathrm{Fin}\; N)^D$ of
  a subset $\gamma \subseteq \mathrm{Fin}\; N$.
- `Combinatorics.HasPolyHJLine`: existence of a nonempty $\gamma \subseteq \mathrm{Fin}\; N$ and a
  point $\alpha \in \mathcal{S}$ disjoint from $\gamma^D$ in every coordinate whose coordinatewise
  insertions $(\alpha_1, \dots, \alpha_j \cup \gamma^D, \dots, \alpha_q)$ all lie in
  $\mathcal{S}$.
- `Combinatorics.DensityPolyHalesJewettFor`, `Combinatorics.DensityPolyHalesJewett`: canonical
  open-conjecture `Prop` predicates, `_def`/`_iff` unfolding lemmas, and finite-host transport
  (`Combinatorics.HasPolyHJLine.of_equiv_fin`).
- `Combinatorics.DensityPolyHalesJewettFor.mono_delta`,
  `Combinatorics.DensityPolyHalesJewettFor.anti_q`,
  `Combinatorics.DensityPolyHalesJewettFor.anti_D`,
  `Combinatorics.DensityPolyHalesJewett.densityHalesJewett`: unconditional monotonicity and
  specialization implications.
- `Combinatorics.densityPolyHalesJewettFor_zero_left`,
  `Combinatorics.densityPolyHalesJewettFor_of_one_le`,
  `Combinatorics.not_densityPolyHalesJewettFor_zero_right`,
  `Combinatorics.not_densityPolyHalesJewettFor_nonpos`: boundary evaluations and sharpness
  counterexamples for `1 ≤ D` and `0 < δ`.
- `Combinatorics.densityPolyHalesJewettFor_one_one`: unconditional proof of the `(q = 1, D = 1)`
  base case from `IsAntichain.sperner` and central binomial bounds.
-/

@[expose] public section

namespace Combinatorics

/-! ### 1. Polynomial Cartesian Powers and Hales--Jewett Configurations -/

section Basic

/-- The $D$-fold Cartesian power $\gamma^D \subseteq (\mathrm{Fin}\; D \to \mathrm{Fin}\; N)$ of
a subset $\gamma \subseteq \mathrm{Fin}\; N$. -/
def polyCubePower {N : ℕ} (D : ℕ) (γ : Finset (Fin N)) : Finset (Fin D → Fin N) :=
  Fintype.piFinset fun _ : Fin D ↦ γ

/-- Definitional equality for `Combinatorics.polyCubePower`. -/
theorem polyCubePower_def {N : ℕ} (D : ℕ) (γ : Finset (Fin N)) :
    polyCubePower D γ = Fintype.piFinset fun _ : Fin D ↦ γ :=
  rfl

/-- Membership characterization for `Combinatorics.polyCubePower`. -/
@[simp, grind =]
theorem mem_polyCubePower_iff {N D : ℕ} {γ : Finset (Fin N)} {x : Fin D → Fin N} :
    x ∈ polyCubePower D γ ↔ ∀ i : Fin D, x i ∈ γ :=
  Fintype.mem_piFinset

/-- Cardinality of `Combinatorics.polyCubePower D γ`. -/
@[simp]
theorem card_polyCubePower {N : ℕ} (D : ℕ) (γ : Finset (Fin N)) :
    (polyCubePower D γ).card = γ.card ^ D := by
  rw [polyCubePower_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- If `γ` is nonempty, then `Combinatorics.polyCubePower D γ` is nonempty for every `D`. -/
theorem polyCubePower_nonempty {N : ℕ} (D : ℕ) {γ : Finset (Fin N)} (hγ : γ.Nonempty) :
    (polyCubePower D γ).Nonempty := by
  obtain ⟨a, ha⟩ := hγ
  exact ⟨fun _ ↦ a, mem_polyCubePower_iff.mpr fun _ ↦ ha⟩

/-- Monotonicity of `Combinatorics.polyCubePower`. -/
theorem polyCubePower_mono {N : ℕ} (D : ℕ) {γ₁ γ₂ : Finset (Fin N)} (h : γ₁ ⊆ γ₂) :
    polyCubePower D γ₁ ⊆ polyCubePower D γ₂ :=
  fun _ hx ↦ mem_polyCubePower_iff.mpr fun i ↦ h (mem_polyCubePower_iff.mp hx i)

/-- At exponent `D = 0`, `polyCubePower 0 γ = Finset.univ` for every `γ : Finset (Fin N)`. -/
@[simp]
theorem polyCubePower_zero {N : ℕ} (γ : Finset (Fin N)) :
    polyCubePower 0 γ = Finset.univ := by
  ext x
  simp only [mem_polyCubePower_iff, Finset.mem_univ, iff_true]
  exact fun i ↦ Fin.elim0 i

/-- Cardinality of the ambient `q`-tuple cube space
$\mathcal{M}_{q, D, N} = (\mathcal{P}((\mathrm{Fin}\; N)^D))^q$. -/
theorem card_polyHJCubeSpace (q D N : ℕ) :
    Fintype.card (Fin q → Finset (Fin D → Fin N)) = 2 ^ (q * N ^ D) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_finset, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm (N ^ D) q]

/-- The ambient cube space $\mathcal{M}_{q, D, N}$ is always nonempty (`card ≥ 1`). -/
theorem card_polyHJCubeSpace_pos (q D N : ℕ) :
    0 < Fintype.card (Fin q → Finset (Fin D → Fin N)) := by
  rw [card_polyHJCubeSpace]
  positivity

/-- A subset $\mathcal{S} \subseteq \mathcal{M}_{q, D, N}$ contains a *polynomial combinatorial
line* if there exist a nonempty subset $\gamma \subseteq \mathrm{Fin}\; N$ and a base tuple
$\alpha \in \mathcal{S}$ disjoint from $\gamma^D$ in each coordinate such that all $q$
coordinatewise insertions $(\alpha_1, \dots, \alpha_j \cup \gamma^D, \dots, \alpha_q)$ belong to
$\mathcal{S}$. -/
def HasPolyHJLine {q D N : ℕ} (S : Finset (Fin q → Finset (Fin D → Fin N))) : Prop :=
  ∃ (γ : Finset (Fin N)) (α : Fin q → Finset (Fin D → Fin N)),
    γ.Nonempty ∧ α ∈ S ∧
      (∀ j : Fin q, Disjoint (α j) (polyCubePower D γ)) ∧
      (∀ j : Fin q, Function.update α j (α j ∪ polyCubePower D γ) ∈ S)

/-- Definitional equality for `Combinatorics.HasPolyHJLine`. -/
theorem hasPolyHJLine_def {q D N : ℕ} (S : Finset (Fin q → Finset (Fin D → Fin N))) :
    HasPolyHJLine S =
      (∃ (γ : Finset (Fin N)) (α : Fin q → Finset (Fin D → Fin N)),
        γ.Nonempty ∧ α ∈ S ∧
          (∀ j : Fin q, Disjoint (α j) (polyCubePower D γ)) ∧
          (∀ j : Fin q, Function.update α j (α j ∪ polyCubePower D γ) ∈ S)) :=
  rfl

/-- Unfolding equivalence for `Combinatorics.HasPolyHJLine`. -/
@[simp, grind =]
theorem hasPolyHJLine_iff {q D N : ℕ} {S : Finset (Fin q → Finset (Fin D → Fin N))} :
    HasPolyHJLine S ↔
      ∃ (γ : Finset (Fin N)) (α : Fin q → Finset (Fin D → Fin N)),
        γ.Nonempty ∧ α ∈ S ∧
          (∀ j : Fin q, Disjoint (α j) (polyCubePower D γ)) ∧
          (∀ j : Fin q, Function.update α j (α j ∪ polyCubePower D γ) ∈ S) :=
  Iff.rfl

/-- Monotonicity of `Combinatorics.HasPolyHJLine` under inclusion `S₁ ⊆ S₂`. -/
theorem HasPolyHJLine.mono {q D N : ℕ} {S₁ S₂ : Finset (Fin q → Finset (Fin D → Fin N))}
    (hS : S₁ ⊆ S₂) (h : HasPolyHJLine S₁) : HasPolyHJLine S₂ := by
  obtain ⟨γ, α, hγ, hα, hdisj, hupd⟩ := h
  exact ⟨γ, α, hγ, hS hα, hdisj, fun j ↦ hS (hupd j)⟩

/-- The empty family never contains a polynomial combinatorial line. -/
theorem not_hasPolyHJLine_empty (q D N : ℕ) :
    ¬ HasPolyHJLine (∅ : Finset (Fin q → Finset (Fin D → Fin N))) := by
  rintro ⟨_, _, _, hα, _⟩
  exact Finset.notMem_empty _ hα

/-- When `1 ≤ q`, no singleton family `{α}` contains a polynomial combinatorial line. -/
theorem not_hasPolyHJLine_singleton {q D N : ℕ} (hq : 1 ≤ q)
    (α₀ : Fin q → Finset (Fin D → Fin N)) :
    ¬ HasPolyHJLine ({α₀} : Finset (Fin q → Finset (Fin D → Fin N))) := by
  rintro ⟨γ, α, hγ, hα, hdisj, hupd⟩
  rw [Finset.mem_singleton] at hα
  subst hα
  let j₀ : Fin q := ⟨0, hq⟩
  have hmem := hupd j₀
  rw [Finset.mem_singleton] at hmem
  have heq := congrFun hmem j₀
  rw [Function.update_self] at heq
  obtain ⟨x, hx⟩ := polyCubePower_nonempty D hγ
  have hx_union : x ∈ α j₀ ∪ polyCubePower D γ := Finset.mem_union_right _ hx
  rw [heq] at hx_union
  exact Finset.disjoint_left.mp (hdisj j₀) hx_union hx

/-- Transport of `Combinatorics.HasPolyHJLine` along any bijection `e : Fin N ≃ ι` onto an
arbitrary host type `ι` (such as `↥α` for a finite subset `α : Finset ℕ`). -/
theorem HasPolyHJLine.of_equiv_fin {ι : Type*} [DecidableEq ι] {q D N : ℕ}
    (e : Fin N ≃ ι) (S : Finset (Fin q → Finset (Fin D → ι)))
    (S₀ : Finset (Fin q → Finset (Fin D → Fin N)))
    (hS₀ : ∀ α, α ∈ S₀ ↔ ∃ β ∈ S, ∀ j : Fin q, α j = (β j).map ⟨fun f ↦ e.symm ∘ f,
      fun _ _ h ↦ funext fun k ↦ e.symm.injective (congrFun h k)⟩)
    (hline : HasPolyHJLine S₀) :
    ∃ (γ : Finset ι) (α : Fin q → Finset (Fin D → ι)),
      γ.Nonempty ∧ α ∈ S ∧
        (∀ j : Fin q, Disjoint (α j) (Fintype.piFinset fun _ : Fin D ↦ γ)) ∧
        (∀ j : Fin q, Function.update α j
          (α j ∪ Fintype.piFinset fun _ : Fin D ↦ γ) ∈ S) := by
  classical
  let pull : (Fin D → ι) ↪ (Fin D → Fin N) :=
    ⟨fun f ↦ e.symm ∘ f, fun _ _ h ↦ funext fun k ↦ e.symm.injective (congrFun h k)⟩
  let push : (Fin D → Fin N) ↪ (Fin D → ι) :=
    ⟨fun f ↦ e ∘ f, fun _ _ h ↦ funext fun k ↦ e.injective (congrFun h k)⟩
  have hpush_pull : ∀ A : Finset (Fin D → ι), (A.map pull).map push = A := by
    intro A
    ext f
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨g, ⟨f', hf', hgf'⟩, hgf⟩
      have hff' : f' = f := funext fun k ↦ by
        have h1 : push g k = f k := congrFun hgf k
        have h2 : pull f' k = g k := congrFun hgf' k
        change e (g k) = f k at h1
        change e.symm (f' k) = g k at h2
        rw [← h2, e.apply_symm_apply] at h1
        exact h1
      exact hff' ▸ hf'
    · intro hf
      refine ⟨pull f, ⟨f, hf, rfl⟩, ?_⟩
      ext k
      change e (e.symm (f k)) = f k
      exact e.apply_symm_apply (f k)
  obtain ⟨γ₀, α₀, hγ₀, hα₀, hdisj₀, hupd₀⟩ := hline
  obtain ⟨α, hαS, hα_eq⟩ := (hS₀ α₀).mp hα₀
  refine ⟨γ₀.map e.toEmbedding, α, hγ₀.map, hαS, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro f hfα hfγ
    rw [Fintype.mem_piFinset] at hfγ
    have hf₀ : pull f ∈ α₀ j := by
      rw [hα_eq j]
      exact Finset.mem_map_of_mem pull hfα
    have hfγ₀ : pull f ∈ polyCubePower D γ₀ := by
      rw [mem_polyCubePower_iff]
      intro k
      obtain ⟨x, hxγ₀, hxk⟩ := Finset.mem_map.mp (hfγ k)
      change e.symm (f k) ∈ γ₀
      rw [← hxk]
      simpa using hxγ₀
    exact Finset.disjoint_left.mp (hdisj₀ j) hf₀ hfγ₀
  · obtain ⟨β, hβS, hβ_eq⟩ := (hS₀ _).mp (hupd₀ j)
    have heq : Function.update α j
        (α j ∪ Fintype.piFinset fun _ : Fin D ↦ γ₀.map e.toEmbedding) = β := by
      ext k f
      by_cases hk : k = j
      · subst hk
        rw [Function.update_self]
        have hpull_eq : (α k).map pull ∪ polyCubePower D γ₀ = (β k).map pull := by
          have h := hβ_eq k
          rw [Function.update_self, hα_eq k] at h
          exact h
        have hmem_map : pull f ∈ (α k).map pull ∪ polyCubePower D γ₀ ↔
            pull f ∈ (β k).map pull := by rw [hpull_eq]
        simp only [Finset.mem_union, Finset.mem_map, mem_polyCubePower_iff, Fintype.mem_piFinset,
          pull, Function.Embedding.coeFn_mk] at hmem_map ⊢
        constructor
        · rintro (hfα | hfγ)
          · have : ∃ a ∈ α k, e.symm ∘ a = e.symm ∘ f := ⟨f, hfα, rfl⟩
            obtain ⟨b, hb, hbf⟩ := hmem_map.mp (Or.inl this)
            have hbf' : b = f := funext fun i ↦ e.symm.injective (congrFun hbf i)
            exact hbf' ▸ hb
          · have : ∀ i : Fin D, e.symm (f i) ∈ γ₀ := fun i ↦ by
              obtain ⟨a, ha, hai⟩ := hfγ i
              rw [← hai]
              simpa using ha
            obtain ⟨b, hb, hbf⟩ := hmem_map.mp (Or.inr this)
            have hbf' : b = f := funext fun i ↦ e.symm.injective (congrFun hbf i)
            exact hbf' ▸ hb
        · intro hfβ
          rcases hmem_map.mpr ⟨f, hfβ, rfl⟩ with ⟨a, ha, haf⟩ | hγ
          · left
            have haf' : a = f := funext fun i ↦ e.symm.injective (congrFun haf i)
            exact haf' ▸ ha
          · right
            intro i
            exact ⟨e.symm (f i), hγ i, by simp⟩
      · rw [Function.update_of_ne hk]
        have hpull_eq : (α k).map pull = (β k).map pull := by
          have h := hβ_eq k
          rw [Function.update_of_ne hk, hα_eq k] at h
          exact h
        have hmap_eq := congrArg (fun T : Finset (Fin D → Fin N) ↦ T.map push) hpull_eq
        rw [hpush_pull (α k), hpush_pull (β k)] at hmap_eq
        rw [hmap_eq]
    exact heq ▸ hβS

end Basic

/-! ### 2. Canonical Open-Conjecture Definitions and Monotonicity -/

section Conjecture

/-- The Density Polynomial Hales--Jewett statement at fixed color count `q`, exponent `D`, and
density threshold `δ`: there exists a threshold `C ≥ 1` such that for every `N ≥ C`, every subset
`S ⊆ Fin q → Finset (Fin D → Fin N)` of density strictly exceeding `δ` contains a polynomial
combinatorial line. -/
def DensityPolyHalesJewettFor (q D : ℕ) (δ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, C ≤ N →
    ∀ S : Finset (Fin q → Finset (Fin D → Fin N)),
      δ < (S.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D → Fin N)) : ℝ) →
      HasPolyHJLine S

/-- Definitional equality for `Combinatorics.DensityPolyHalesJewettFor`. -/
theorem densityPolyHalesJewettFor_def (q D : ℕ) (δ : ℝ) :
    DensityPolyHalesJewettFor q D δ =
      (∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, C ≤ N →
        ∀ S : Finset (Fin q → Finset (Fin D → Fin N)),
          δ < (S.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D → Fin N)) : ℝ) →
          HasPolyHJLine S) :=
  rfl

/-- Unfolding equivalence for `Combinatorics.DensityPolyHalesJewettFor`. -/
@[simp, grind =]
theorem densityPolyHalesJewettFor_iff {q D : ℕ} {δ : ℝ} :
    DensityPolyHalesJewettFor q D δ ↔
      ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, C ≤ N →
        ∀ S : Finset (Fin q → Finset (Fin D → Fin N)),
          δ < (S.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D → Fin N)) : ℝ) →
          HasPolyHJLine S :=
  Iff.rfl

/-- The **Density Polynomial Hales--Jewett conjecture** (`DPHJ`, Bergelson 1996, *Ergodic Ramsey
theory — An Update*, p. 56): for all positive integers `q ≥ 1`, `D ≥ 1` and every `δ > 0`,
`Combinatorics.DensityPolyHalesJewettFor q D δ` holds. -/
def DensityPolyHalesJewett : Prop :=
  ∀ q D : ℕ, 1 ≤ q → 1 ≤ D → ∀ δ : ℝ, 0 < δ → DensityPolyHalesJewettFor q D δ

/-- Definitional equality for `Combinatorics.DensityPolyHalesJewett`. -/
theorem densityPolyHalesJewett_def :
    DensityPolyHalesJewett =
      (∀ q D : ℕ, 1 ≤ q → 1 ≤ D → ∀ δ : ℝ, 0 < δ → DensityPolyHalesJewettFor q D δ) :=
  rfl

/-- Unfolding equivalence for `Combinatorics.DensityPolyHalesJewett`. -/
@[simp, grind =]
theorem densityPolyHalesJewett_iff :
    DensityPolyHalesJewett ↔
      ∀ q D : ℕ, 1 ≤ q → 1 ≤ D → ∀ δ : ℝ, 0 < δ → DensityPolyHalesJewettFor q D δ :=
  Iff.rfl

/-- `Combinatorics.DensityPolyHalesJewett` specializes at `D = 1` to
`Combinatorics.DensityPolyHalesJewettFor q 1 δ` for all `q ≥ 1` and `δ > 0`. -/
theorem DensityPolyHalesJewett.densityHalesJewett (h : DensityPolyHalesJewett)
    {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    DensityPolyHalesJewettFor q 1 δ :=
  h q 1 hq le_rfl δ hδ

/-- Monotonicity in the density threshold `δ`: increasing `δ` weakens the hypothesis. -/
theorem DensityPolyHalesJewettFor.mono_delta {q D : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (h : DensityPolyHalesJewettFor q D δ₁) : DensityPolyHalesJewettFor q D δ₂ := by
  obtain ⟨C, hC, hN⟩ := h
  exact ⟨C, hC, fun N hCN S hS ↦ hN N hCN S (lt_of_le_of_lt hδ hS)⟩

/-- Antitonicity in the color count `q`: `DPHJ` at `q₂` colors implies `DPHJ` at `q₁ ≤ q₂`
colors with the exact same threshold `C`. -/
theorem DensityPolyHalesJewettFor.anti_q {q₁ q₂ D : ℕ} {δ : ℝ} (hq : q₁ ≤ q₂)
    (h : DensityPolyHalesJewettFor q₂ D δ) : DensityPolyHalesJewettFor q₁ D δ := by
  classical
  obtain ⟨C, hC, hN⟩ := h
  refine ⟨C, hC, fun N hCN S hS ↦ ?_⟩
  let restrict : (Fin q₂ → Finset (Fin D → Fin N)) → (Fin q₁ → Finset (Fin D → Fin N)) :=
    fun β i ↦ β (Fin.castLE hq i)
  let S₂ : Finset (Fin q₂ → Finset (Fin D → Fin N)) :=
    Finset.univ.filter fun β ↦ restrict β ∈ S
  have hS₂_card : S₂.card = S.card * 2 ^ ((q₂ - q₁) * N ^ D) := by
    let e : (Fin q₂ → Finset (Fin D → Fin N)) ≃
        (Fin q₁ → Finset (Fin D → Fin N)) ×
          ({j : Fin q₂ // q₁ ≤ j.1} → Finset (Fin D → Fin N)) :=
      { toFun := fun β ↦ (restrict β, fun j ↦ β j.1)
        invFun := fun p j ↦ if hj : j.1 < q₁ then p.1 ⟨j.1, hj⟩
          else p.2 ⟨j, Nat.le_of_not_lt hj⟩
        left_inv := fun β ↦ funext fun j ↦ by
          by_cases hj : j.1 < q₁
          · simp [restrict, hj]
          · simp [hj]
        right_inv := fun p ↦ Prod.ext
          (funext fun i ↦ by simp [restrict, Fin.is_lt])
          (funext fun j ↦ by
            have hj : ¬ j.1 < q₁ := not_lt_of_ge j.2
            simp [hj]) }
    let restCard := Fintype.card ({j : Fin q₂ // q₁ ≤ j.1} → Finset (Fin D → Fin N))
    have hbij : S₂.card = S.card * restCard := by
      have hmap : S₂.image e = S ×ˢ Finset.univ := by
        ext ⟨α₁, α₂⟩
        simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product]
        constructor
        · rintro ⟨β, hβS, hβ_eq⟩
          have h1 : restrict β = α₁ := congrArg Prod.fst hβ_eq
          exact ⟨h1 ▸ hβS, trivial⟩
        · rintro ⟨hα₁, _⟩
          exact ⟨e.symm (α₁, α₂), by simpa [e, restrict, Fin.is_lt] using hα₁, e.apply_symm_apply _⟩
      rw [← Finset.card_image_of_injective S₂ e.injective, hmap, Finset.card_product,
        Finset.card_univ]
    have hrest_eq : restCard = 2 ^ ((q₂ - q₁) * N ^ D) := by
      have hsub_card : Fintype.card {j : Fin q₂ // q₁ ≤ j.1} = q₂ - q₁ := by
        let e' : {j : Fin q₂ // q₁ ≤ j.1} ≃ Fin (q₂ - q₁) :=
          { toFun := fun j ↦ ⟨j.1.1 - q₁, by omega⟩
            invFun := fun k ↦ ⟨⟨q₁ + k.1, by omega⟩, by simp⟩
            left_inv := fun j ↦ by ext; have := j.2; simp; omega
            right_inv := fun k ↦ by ext; simp }
        rw [Fintype.card_congr e', Fintype.card_fin]
      dsimp only [restCard]
      rw [Fintype.card_fun, hsub_card, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul, mul_comm (N ^ D) (q₂ - q₁)]
    rw [hbij, hrest_eq]
  have hS₂_dens :
      δ < (S₂.card : ℝ) / (Fintype.card (Fin q₂ → Finset (Fin D → Fin N)) : ℝ) := by
    have hEq_rat :
        (S₂.card : ℝ) / (Fintype.card (Fin q₂ → Finset (Fin D → Fin N)) : ℝ) =
          (S.card : ℝ) / (Fintype.card (Fin q₁ → Finset (Fin D → Fin N)) : ℝ) := by
      have hcard1 : (Fintype.card (Fin q₁ → Finset (Fin D → Fin N)) : ℝ) ≠ 0 := by
        exact_mod_cast (card_polyHJCubeSpace_pos q₁ D N).ne'
      have hcard2 : (Fintype.card (Fin q₂ → Finset (Fin D → Fin N)) : ℝ) ≠ 0 := by
        exact_mod_cast (card_polyHJCubeSpace_pos q₂ D N).ne'
      rw [div_eq_div_iff hcard2 hcard1]
      rw [card_polyHJCubeSpace q₂ D N, card_polyHJCubeSpace q₁ D N]
      have hsplit : q₂ * N ^ D = q₁ * N ^ D + (q₂ - q₁) * N ^ D := by
        rw [← add_mul, Nat.add_sub_of_le hq]
      have hnat : S₂.card * 2 ^ (q₁ * N ^ D) = S.card * 2 ^ (q₂ * N ^ D) := by
        rw [hS₂_card, hsplit, pow_add, mul_assoc]
        ring
      exact_mod_cast hnat
    rwa [hEq_rat]
  obtain ⟨γ, β, hγ, hβ, hdisj, hupd⟩ := hN N hCN S₂ hS₂_dens
  rw [Finset.mem_filter] at hβ
  refine ⟨γ, restrict β, hγ, hβ.2, fun i ↦ hdisj (Fin.castLE hq i), fun i ↦ ?_⟩
  have hupd_mem := hupd (Fin.castLE hq i)
  rw [Finset.mem_filter] at hupd_mem
  convert hupd_mem.2 using 2
  ext k
  by_cases hki : k = i
  · subst hki
    simp [restrict]
  · have hcast : Fin.castLE hq k ≠ Fin.castLE hq i := fun h ↦
      hki (Fin.ext (congrArg (Fin.val : Fin q₂ → ℕ) h))
    simp [restrict, hki, hcast]

/-- Antitonicity in the polynomial degree exponent `D` (`1 ≤ D₁ ≤ D₂`): `DPHJ` at degree `D₂`
implies `DPHJ` at degree `D₁` with the exact same threshold `C`. -/
theorem DensityPolyHalesJewettFor.anti_D {q D₁ D₂ : ℕ} {δ : ℝ} (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂)
    (h : DensityPolyHalesJewettFor q D₂ δ) : DensityPolyHalesJewettFor q D₁ δ := by
  classical
  obtain ⟨C, hC, hN⟩ := h
  refine ⟨C, hC, fun N hCN S hS ↦ ?_⟩
  let i₀ : Fin D₁ := ⟨0, hD₁⟩
  let embed : (Fin D₁ → Fin N) → (Fin D₂ → Fin N) :=
    fun y k ↦ if hk : k.1 < D₁ then y ⟨k.1, hk⟩ else y i₀
  have hembed_inj : Function.Injective embed := fun y₁ y₂ heq ↦ funext fun i ↦ by
    have hki : embed y₁ ⟨i.1, lt_of_lt_of_le i.2 hD⟩ =
        embed y₂ ⟨i.1, lt_of_lt_of_le i.2 hD⟩ := congrFun heq _
    simpa [embed, i.2] using hki
  let res : Finset (Fin D₂ → Fin N) → Finset (Fin D₁ → Fin N) :=
    fun A ↦ Finset.univ.filter fun y ↦ embed y ∈ A
  let S₂ : Finset (Fin q → Finset (Fin D₂ → Fin N)) :=
    Finset.univ.filter fun α ↦ (fun j ↦ res (α j)) ∈ S
  let off : Type := {x : Fin D₂ → Fin N // x ∉ Set.range embed}
  let resPair : Finset (Fin D₂ → Fin N) ≃ Finset (Fin D₁ → Fin N) × Finset off :=
    { toFun := fun A ↦ (res A, Finset.univ.filter fun x : off ↦ x.1 ∈ A)
      invFun := fun p ↦
        (p.1.map ⟨embed, hembed_inj⟩) ∪ (p.2.map ⟨Subtype.val, Subtype.val_injective⟩)
      left_inv := fun A ↦ by
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, res, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨y, hy, rfl⟩ | ⟨⟨z, hz⟩, hzA, rfl⟩) <;> assumption
        · intro hxA
          by_cases hx : x ∈ Set.range embed
          · obtain ⟨y, rfl⟩ := hx
            exact Or.inl ⟨y, hxA, rfl⟩
          · exact Or.inr ⟨⟨x, hx⟩, hxA, rfl⟩
      right_inv := fun ⟨A₁, A₂⟩ ↦ Prod.ext
        (by
          ext y
          simp only [res, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨y', hy', hyy'⟩ | ⟨⟨z, hz⟩, _, hzy⟩)
            · exact hembed_inj hyy' ▸ hy'
            · exact False.elim (hz ⟨y, hzy.symm⟩)
          · intro hy
            exact Or.inl ⟨y, hy, rfl⟩)
        (by
          ext ⟨x, hx⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨y, _, hyx⟩ | ⟨⟨z, hz⟩, hzA, hzx⟩)
            · exact False.elim (hx ⟨y, hyx⟩)
            · have heq : (⟨x, hx⟩ : off) = ⟨z, hz⟩ := Subtype.ext hzx.symm
              rwa [heq]
          · intro hxA
            exact Or.inr ⟨⟨x, hx⟩, hxA, rfl⟩) }
  let eAll : (Fin q → Finset (Fin D₂ → Fin N)) ≃
      (Fin q → Finset (Fin D₁ → Fin N)) × (Fin q → Finset off) :=
    { toFun := fun α ↦ (fun j ↦ (resPair (α j)).1, fun j ↦ (resPair (α j)).2)
      invFun := fun p j ↦ resPair.symm (p.1 j, p.2 j)
      left_inv := fun α ↦ funext fun j ↦ resPair.symm_apply_apply (α j)
      right_inv := fun p ↦ Prod.ext
        (funext fun j ↦ congrArg Prod.fst (resPair.apply_symm_apply (p.1 j, p.2 j)))
        (funext fun j ↦ congrArg Prod.snd (resPair.apply_symm_apply (p.1 j, p.2 j))) }
  have heAll_fst : ∀ α, (eAll α).1 = fun j ↦ res (α j) := fun _ ↦ rfl
  have hS₂_dens :
      δ < (S₂.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D₂ → Fin N)) : ℝ) := by
    have hmap : S₂.image eAll = S ×ˢ Finset.univ := by
      ext ⟨α₁, α₂⟩
      simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      constructor
      · rintro ⟨β, hβS, hβ_eq⟩
        have h1 : (eAll β).1 = α₁ := congrArg Prod.fst hβ_eq
        exact ⟨by simpa [heAll_fst] using h1 ▸ hβS, trivial⟩
      · rintro ⟨hα₁, _⟩
        refine ⟨eAll.symm (α₁, α₂), ?_, eAll.apply_symm_apply _⟩
        have hres_symm : ∀ A₁ A₂, res (resPair.symm (A₁, A₂)) = A₁ := fun A₁ A₂ ↦
          congrArg Prod.fst (resPair.apply_symm_apply (A₁, A₂))
        change (fun j ↦ res (resPair.symm (α₁ j, α₂ j))) ∈ S
        simpa only [hres_symm] using hα₁
    have hS₂_card : S₂.card = S.card * Fintype.card (Fin q → Finset off) := by
      rw [← Finset.card_image_of_injective S₂ eAll.injective, hmap, Finset.card_product,
        Finset.card_univ]
    have htotal : Fintype.card (Fin q → Finset (Fin D₂ → Fin N)) =
        Fintype.card (Fin q → Finset (Fin D₁ → Fin N)) * Fintype.card (Fin q → Finset off) := by
      rw [Fintype.card_congr eAll, Fintype.card_prod]
    have hpos_off : (Fintype.card (Fin q → Finset off) : ℝ) ≠ 0 := by positivity
    have hEq_rat :
        (S₂.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D₂ → Fin N)) : ℝ) =
          (S.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D₁ → Fin N)) : ℝ) := by
      rw [hS₂_card, htotal]
      push_cast
      exact mul_div_mul_right _ _ hpos_off
    rwa [hEq_rat]
  obtain ⟨γ, α, hγ, hαS₂, hdisj, hupd⟩ := hN N hCN S₂ hS₂_dens
  rw [Finset.mem_filter] at hαS₂
  have hembed_cube : ∀ y : Fin D₁ → Fin N, embed y ∈ polyCubePower D₂ γ ↔ y ∈ polyCubePower D₁ γ :=
    fun y ↦ by
      simp only [mem_polyCubePower_iff, embed]
      constructor
      · intro h k
        simpa [k.2] using h ⟨k.1, lt_of_lt_of_le k.2 hD⟩
      · intro h k
        split_ifs with hk
        · exact h ⟨k.1, hk⟩
        · exact h i₀
  have hres_cube : res (polyCubePower D₂ γ) = polyCubePower D₁ γ := by
    ext y
    simp only [res, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hembed_cube y
  have hres_union : ∀ A B : Finset (Fin D₂ → Fin N), res (A ∪ B) = res A ∪ res B := fun A B ↦ by
    ext y
    simp [res]
  refine ⟨γ, fun j ↦ res (α j), hγ, hαS₂.2, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    dsimp only [res] at hy₁
    rw [Finset.mem_filter] at hy₁
    exact Finset.disjoint_left.mp (hdisj j) hy₁.2 ((hembed_cube y).mpr hy₂)
  · have hupd_mem := hupd j
    rw [Finset.mem_filter] at hupd_mem
    have heq : Function.update (fun i ↦ res (α i)) j (res (α j) ∪ polyCubePower D₁ γ) =
        fun i ↦ res (Function.update α j (α j ∪ polyCubePower D₂ γ) i) := by
      ext i y
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, Function.update_self, hres_union, hres_cube]
      · rw [Function.update_of_ne hij, Function.update_of_ne hij]
    rw [heq]
    exact hupd_mem.2

end Conjecture

/-! ### 3. Boundary Evaluations, Sharpness Counterexamples, and Sperner Base Case -/

section BaseAndSharpness

/-- With `q = 0` colors, `Combinatorics.DensityPolyHalesJewettFor 0 D δ` holds vacuously for all
`D : ℕ` and `δ > 0` (`C = 1`). -/
theorem densityPolyHalesJewettFor_zero_left (D : ℕ) {δ : ℝ} (_hδ : 0 < δ) :
    DensityPolyHalesJewettFor 0 D δ := by
  refine ⟨1, le_rfl, fun N hN S _ ↦ ?_⟩
  have hNpos : 0 < N := hN
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [Finset.card_empty, Nat.cast_zero, zero_div] at *
    linarith
  obtain ⟨α, hα⟩ := hS_ne
  exact ⟨{⟨0, hNpos⟩}, α, Finset.singleton_nonempty _, hα,
    fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩

/-- Whenever `1 ≤ δ`, `Combinatorics.DensityPolyHalesJewettFor q D δ` holds vacuously (`C = 1`). -/
theorem densityPolyHalesJewettFor_of_one_le (q D : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    DensityPolyHalesJewettFor q D δ := by
  refine ⟨1, le_rfl, fun N _ S hS ↦ ?_⟩
  have hle : (S.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D → Fin N)) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (card_polyHJCubeSpace_pos q D N))]
    exact Nat.cast_le.mpr (Finset.card_le_univ S)
  linarith

/-- Sharpness of `1 ≤ D`: at `D = 0` and any `1 ≤ q`, `DensityPolyHalesJewettFor q 0 δ` fails
whenever `δ < 1 / 2 ^ q`. -/
theorem not_densityPolyHalesJewettFor_zero_right {q : ℕ} (hq : 1 ≤ q) {δ : ℝ}
    (hδ : δ < 1 / (2 : ℝ) ^ q) : ¬ DensityPolyHalesJewettFor q 0 δ := by
  intro h
  obtain ⟨C, _, hN⟩ := h
  let j₀ : Fin q := ⟨0, hq⟩
  let S : Finset (Fin q → Finset (Fin 0 → Fin C)) :=
    Finset.univ.filter fun α ↦ α j₀ = Finset.univ
  let e : (Fin q → Finset (Fin 0 → Fin C)) ≃
      Finset (Fin 0 → Fin C) × ({j : Fin q // j ≠ j₀} → Finset (Fin 0 → Fin C)) :=
    { toFun := fun α ↦ (α j₀, fun j ↦ α j.1)
      invFun := fun p j ↦ if hj : j = j₀ then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun α ↦ funext fun j ↦ by by_cases hj : j = j₀ <;> simp [hj]
      right_inv := fun p ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
  have hS_img : S.image e = {Finset.univ} ×ˢ Finset.univ := by
    ext ⟨A, β⟩
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨α, hα, hα_eq⟩
      exact ⟨(congrArg Prod.fst hα_eq).symm.trans hα, trivial⟩
    · rintro ⟨rfl, _⟩
      exact ⟨e.symm (Finset.univ, β), by simp [e], e.apply_symm_apply _⟩
  have hS_card : S.card = 2 ^ (q - 1) := by
    have hsub : Fintype.card {j : Fin q // j ≠ j₀} = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [← Finset.card_image_of_injective S e.injective, hS_img, Finset.card_product,
      Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fun, hsub, Fintype.card_finset,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero, pow_one]
  have hS_dens :
      δ < (S.card : ℝ) / (Fintype.card (Fin q → Finset (Fin 0 → Fin C)) : ℝ) := by
    rw [hS_card, card_polyHJCubeSpace, pow_zero, mul_one]
    have hpow : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_add, pow_one, mul_comm]
    have hEq : ((2 ^ (q - 1) : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ) = 1 / 2 := by
      push_cast
      rw [hpow]
      have hne : (2 : ℝ) ^ (q - 1) ≠ 0 := by positivity
      field_simp
    have hq2 : (1 / (2 : ℝ) ^ q) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq
    linarith
  obtain ⟨γ, α, hγ, hαS, hdisj, _⟩ := hN C le_rfl S hS_dens
  rw [Finset.mem_filter] at hαS
  have hd := hdisj j₀
  rw [hαS.2, polyCubePower_zero] at hd
  exact False.elim (Finset.disjoint_left.mp hd (Finset.mem_univ (Fin.elim0 : Fin 0 → Fin C))
    (Finset.mem_univ _))

/-- Sharpness of `0 < δ`: at `δ = 0` and any `1 ≤ q`, `DensityPolyHalesJewettFor q D 0` fails. -/
theorem not_densityPolyHalesJewettFor_nonpos {q : ℕ} (hq : 1 ≤ q) (D : ℕ) {δ : ℝ}
    (hδ : δ ≤ 0) : ¬ DensityPolyHalesJewettFor q D δ := by
  intro h
  obtain ⟨C, _, hN⟩ := h
  let S : Finset (Fin q → Finset (Fin D → Fin C)) := {fun _ ↦ ∅}
  have hS_dens :
      δ < (S.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D → Fin C)) : ℝ) := by
    have hpos : (0 : ℝ) < (S.card : ℝ) / (Fintype.card (Fin q → Finset (Fin D → Fin C)) : ℝ) := by
      have hcard : (0 : ℝ) < (Fintype.card (Fin q → Finset (Fin D → Fin C)) : ℝ) :=
        Nat.cast_pos.mpr (card_polyHJCubeSpace_pos q D C)
      rw [Finset.card_singleton]
      positivity
    linarith
  exact not_hasPolyHJLine_singleton hq (fun _ ↦ ∅) (hN C le_rfl S hS_dens)

private lemma centralBinom_sq_mul_le (n : ℕ) :
    (2 * n + 1) * (Nat.centralBinom n) ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    have hstep := Nat.succ_mul_centralBinom_succ n
    have hquad : (2 * n + 3) * (2 * n + 1) ≤ (2 * (n + 1)) ^ 2 := by
      nlinarith
    have hmul : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (Nat.centralBinom (n + 1)) ^ 2) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (Nat.centralBinom (n + 1)) ^ 2)
          = (2 * n + 3) * ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
        _ = (2 * n + 3) * (2 * (2 * n + 1) * Nat.centralBinom n) ^ 2 := by rw [hstep]
        _ = 4 * ((2 * n + 3) * (2 * n + 1)) * ((2 * n + 1) * (Nat.centralBinom n) ^ 2) := by
            ring
        _ ≤ 4 * (2 * (n + 1)) ^ 2 * 16 ^ n :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hquad) ih
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by
            rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma choose_middle_sq_mul_le (N : ℕ) :
    (N + 1) * (N.choose (N / 2)) ^ 2 ≤ 2 * (2 ^ N) ^ 2 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv, ← Nat.centralBinom_eq_two_mul_choose]
    have h16 : (16 : ℕ) ^ m = (2 ^ (2 * m)) ^ 2 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      omega
    calc (2 * m + 1) * (Nat.centralBinom m) ^ 2
        ≤ 16 ^ m := centralBinom_sq_mul_le m
      _ = (2 ^ (2 * m)) ^ 2 := h16
      _ ≤ 2 * (2 ^ (2 * m)) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      have h := Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)
      have hsub : 2 * m + 1 - (m + 1) = m := by omega
      rw [hsub] at h
      exact h.symm
    have hdouble : 2 * (2 * m + 1).choose m = Nat.centralBinom (m + 1) := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Nat.choose_succ_succ, hsymm, two_mul]
    have hcb := centralBinom_sq_mul_le (m + 1)
    have hle : 4 * (2 * m + 2) * ((2 * m + 1).choose m) ^ 2 ≤ 16 ^ (m + 1) := by
      calc 4 * (2 * m + 2) * ((2 * m + 1).choose m) ^ 2
          = (2 * m + 2) * (2 * (2 * m + 1).choose m) ^ 2 := by ring
        _ = (2 * m + 2) * (Nat.centralBinom (m + 1)) ^ 2 := by rw [hdouble]
        _ ≤ (2 * (m + 1) + 1) * (Nat.centralBinom (m + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ 16 ^ (m + 1) := hcb
    have h16 : (16 : ℕ) ^ (m + 1) = 4 * (2 ^ (2 * m + 1)) ^ 2 := by
      calc (16 : ℕ) ^ (m + 1) = (2 ^ 4) ^ (m + 1) := by norm_num
        _ = 2 ^ 2 * 2 ^ (2 * (2 * m + 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
        _ = 4 * (2 ^ (2 * m + 1)) ^ 2 := by
            rw [pow_mul']
            ring
    rw [h16] at hle
    have hle' : 4 * ((2 * m + 1 + 1) * ((2 * m + 1).choose m) ^ 2) ≤
        4 * (2 * (2 ^ (2 * m + 1)) ^ 2) := by
      calc 4 * ((2 * m + 1 + 1) * ((2 * m + 1).choose m) ^ 2)
          = 4 * (2 * m + 2) * ((2 * m + 1).choose m) ^ 2 := by ring
        _ ≤ 4 * (2 ^ (2 * m + 1)) ^ 2 := hle
        _ ≤ 4 * (2 * (2 ^ (2 * m + 1)) ^ 2) := by omega
    exact Nat.le_of_mul_le_mul_left hle' (by omega)

/-- Unconditional Sperner base case `(q = 1, D = 1)` of the Density Polynomial Hales--Jewett
conjecture, proved under standard Lean axioms via `IsAntichain.sperner`. -/
theorem densityPolyHalesJewettFor_one_one {δ : ℝ} (hδ : 0 < δ) :
    DensityPolyHalesJewettFor 1 1 δ := by
  classical
  obtain ⟨C, hC_gt⟩ := exists_nat_gt (2 / δ ^ 2)
  refine ⟨C + 1, by omega, fun N hCN S hS ↦ ?_⟩
  let toSet : (Fin 1 → Finset (Fin 1 → Fin N)) ≃ Finset (Fin N) :=
    { toFun := fun α ↦ (α 0).image fun f ↦ f 0
      invFun := fun A _ ↦ A.image fun a _ ↦ a
      left_inv := fun α ↦ funext fun i ↦ by
        rw [Fin.eq_zero i]
        ext f
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨a, ⟨g, hg, rfl⟩, rfl⟩
          convert hg using 1
          ext k; rw [Fin.eq_zero k]
        · intro hf
          refine ⟨f 0, ⟨f, hf, rfl⟩, ?_⟩
          ext k; rw [Fin.eq_zero k]
      right_inv := fun A ↦ by
        ext a
        simp }
  let 𝒜 : Finset (Finset (Fin N)) := S.image toSet
  have h𝒜_card : 𝒜.card = S.card := Finset.card_image_of_injective S toSet.injective
  have hcard_space : Fintype.card (Fin 1 → Finset (Fin 1 → Fin N)) = 2 ^ N := by
    rw [card_polyHJCubeSpace]; simp
  rw [hcard_space] at hS
  push_cast at hS
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hsperner_lt : (N.choose (N / 2) : ℝ) < (𝒜.card : ℝ) := by
    have hN_gt : 2 / δ ^ 2 < (N + 1 : ℝ) := by
      have hle : (C : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hsq : ((N.choose (N / 2) : ℝ) / (2 : ℝ) ^ N) ^ 2 ≤ 2 / ((N + 1 : ℕ) : ℝ) := by
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [div_pow, div_le_div_iff₀ (by positivity) hN1_pos]
      have hcast : ((N + 1 : ℕ) : ℝ) * (N.choose (N / 2) : ℝ) ^ 2 ≤
          2 * ((2 : ℝ) ^ N) ^ 2 := by
        exact_mod_cast choose_middle_sq_mul_le N
      linarith
    have hbound : ((N.choose (N / 2) : ℝ) / (2 : ℝ) ^ N) ^ 2 < δ ^ 2 := by
      refine lt_of_le_of_lt hsq ?_
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
      have hmul := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (by exact_mod_cast hN_gt :
        2 / δ ^ 2 < ((N + 1 : ℕ) : ℝ))
      linarith
    have hdiv_lt : (N.choose (N / 2) : ℝ) / (2 : ℝ) ^ N < δ := by
      by_contra! hge
      have := pow_le_pow_left₀ hδ.le hge 2
      linarith
    have hlt_S : (N.choose (N / 2) : ℝ) < (S.card : ℝ) := by
      have h1 : (N.choose (N / 2) : ℝ) < δ * (2 : ℝ) ^ N :=
        (div_lt_iff₀ hpow_pos).mp hdiv_lt
      have h2 : δ * (2 : ℝ) ^ N < (S.card : ℝ) := (lt_div_iff₀ hpow_pos).mp hS
      exact lt_trans h1 h2
    rwa [h𝒜_card]
  have hnot_anti : ¬ IsAntichain (· ⊆ ·) (SetLike.coe 𝒜) := by
    intro hanti
    have hs := hanti.sperner
    rw [Fintype.card_fin] at hs
    have hs_real : (𝒜.card : ℝ) ≤ (N.choose (N / 2) : ℝ) := Nat.cast_le.mpr hs
    linarith
  dsimp only [IsAntichain, Set.Pairwise] at hnot_anti
  push Not at hnot_anti
  obtain ⟨A, hA𝒜, B, hB𝒜, hne, hAB_not⟩ := hnot_anti
  have hAB : A ⊆ B := by simpa using hAB_not
  let γ : Finset (Fin N) := B \ A
  have hγ_ne : γ.Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
    hne (Finset.Subset.antisymm hAB hsub)
  rw [Finset.mem_coe, Finset.mem_image] at hA𝒜 hB𝒜
  obtain ⟨α, hαS, hα_eq⟩ := hA𝒜
  obtain ⟨β, hβS, hβ_eq⟩ := hB𝒜
  refine ⟨γ, α, hγ_ne, hαS, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Fin.eq_zero j, Finset.disjoint_left]
    intro f hfα hfγ
    rw [mem_polyCubePower_iff] at hfγ
    have hf0 : f 0 ∈ γ := hfγ 0
    have hf0_A : f 0 ∈ A := by
      rw [← hα_eq]
      exact Finset.mem_image_of_mem _ hfα
    exact (Finset.mem_sdiff.mp hf0).2 hf0_A
  · rw [Fin.eq_zero j]
    have hupd_eq : Function.update α 0 (α 0 ∪ polyCubePower 1 γ) = β := by
      ext i f
      rw [Fin.eq_zero i, Function.update_self, Finset.mem_union, mem_polyCubePower_iff]
      have h0A : f 0 ∈ A ↔ f ∈ α 0 := by
        rw [← hα_eq]
        change f 0 ∈ (α 0).image (fun g ↦ g 0) ↔ f ∈ α 0
        rw [Finset.mem_image]
        constructor
        · rintro ⟨g, hg, hgf⟩
          convert hg using 1
          ext k; rw [Fin.eq_zero k, hgf]
        · intro hf
          exact ⟨f, hf, rfl⟩
      have h0B : f 0 ∈ B ↔ f ∈ β 0 := by
        rw [← hβ_eq]
        change f 0 ∈ (β 0).image (fun g ↦ g 0) ↔ f ∈ β 0
        rw [Finset.mem_image]
        constructor
        · rintro ⟨g, hg, hgf⟩
          convert hg using 1
          ext k; rw [Fin.eq_zero k, hgf]
        · intro hf
          exact ⟨f, hf, rfl⟩
      rw [← h0A, ← h0B]
      constructor
      · rintro (hfA | hfγ)
        · exact hAB hfA
        · exact (Finset.mem_sdiff.mp (hfγ 0)).1
      · intro hfB
        by_cases hfA : f 0 ∈ A
        · exact Or.inl hfA
        · exact Or.inr fun k ↦ by
            rw [Fin.eq_zero k]
            exact Finset.mem_sdiff.mpr ⟨hfB, hfA⟩
    rwa [hupd_eq]

/-- Concrete nontrivial positive witness: the full `2`-color `2`-dimensional cube space at `N = 1`
contains a polynomial combinatorial line (`q = 2, D = 2, N = 1`). -/
theorem exists_hasPolyHJLine_two_two_one :
    ∃ S : Finset (Fin 2 → Finset (Fin 2 → Fin 1)), HasPolyHJLine S := by
  refine ⟨Finset.univ, {0}, fun _ ↦ ∅, Finset.singleton_nonempty 0, Finset.mem_univ _,
    fun _ ↦ Finset.disjoint_empty_left _, fun _ ↦ Finset.mem_univ _⟩

/-- Concrete nontrivial negative witness: a singleton family in `Fin 2 → Finset (Fin 2 → Fin 1)`
never contains a polynomial combinatorial line (`q = 2, D = 2, N = 1`). -/
theorem exists_not_hasPolyHJLine_singleton :
    ∃ S : Finset (Fin 2 → Finset (Fin 2 → Fin 1)), S.Nonempty ∧ ¬ HasPolyHJLine S :=
  ⟨{fun _ ↦ ∅}, Finset.singleton_nonempty _, not_hasPolyHJLine_singleton (by omega) _⟩

end BaseAndSharpness

end Combinatorics
