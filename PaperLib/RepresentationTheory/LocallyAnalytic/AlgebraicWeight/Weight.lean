module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Integral Torus Weights, Hodge--Tate Translation, Companion Reflections, and Determinant Characters

For commutative rings `K` and `E` and ring homomorphisms `emb : ι → (K →+* E)`, this module
develops the combinatorial weight layer for multi-embedding algebraic weight representations of
$\mathrm{GL}_2(K)$:

* dominant integral torus weights (`Representation.IsDominantWeightOn`) and regular Hodge--Tate
  weight profiles (`Representation.IsRegularHTWeightOn`) supported on `S ⊆ ι`,
* the Hodge--Tate to algebraic weight translation (`Representation.algWeightOfHT`) and diagonal
  weight shifts (`Representation.diagWeightShift`),
* companion reflections (`Representation.companionWeightRefl`) and companion algebraic weight
  shifts (`Representation.companionAlgWeightShift`), and
* multi-embedding determinant characters $\det^{m_S} : \mathrm{GL}_2(K) \to E^\times$
  (`Representation.algDetChar`).

## Main declarations

* `Representation.IsDominantWeightOn`, `Representation.IsRegularHTWeightOn`,
  `Representation.algWeightOfHT`, `Representation.isDominantWeightOn_algWeightOfHT_iff`
* `Representation.diagWeightShift`, `Representation.companionWeightRefl`,
  `Representation.companionAlgWeightShift`, `Representation.algWeightOfHT_companionWeightRefl`
* `Representation.algDetChar`, `Representation.algDetChar_union`
-/

public section

namespace Representation

/-! ### Integral torus weights, Hodge--Tate translation, and companion reflections -/

section IntegralWeights

variable {ι : Type*}

/-- An integral torus weight `h : (ι → ℤ) × (ι → ℤ)` is **dominant on** `S ⊆ ι` if
`h.2 σ ≤ h.1 σ` for every `σ ∈ S`. -/
def IsDominantWeightOn (S : Set ι) (h : (ι → ℤ) × (ι → ℤ)) : Prop :=
  ∀ σ ∈ S, h.2 σ ≤ h.1 σ

@[simp, grind =] lemma isDominantWeightOn_iff (S : Set ι) (h : (ι → ℤ) × (ι → ℤ)) :
    IsDominantWeightOn S h ↔ ∀ σ ∈ S, h.2 σ ≤ h.1 σ := by rfl

/-- Dominance on a subset is anti-monotone in the subset. -/
lemma IsDominantWeightOn.mono {S₁ S₂ : Set ι} {h : (ι → ℤ) × (ι → ℤ)}
    (hdom : IsDominantWeightOn S₂ h) (hsub : S₁ ⊆ S₂) : IsDominantWeightOn S₁ h :=
  fun σ hσ ↦ hdom σ (hsub hσ)

/-- Every integral torus weight is vacuously dominant on the empty set. -/
lemma isDominantWeightOn_empty (h : (ι → ℤ) × (ι → ℤ)) :
    IsDominantWeightOn (∅ : Set ι) h := fun _ hσ ↦ False.elim hσ

/-- The zero integral torus weight is dominant on every subset `S ⊆ ι`. -/
lemma isDominantWeightOn_zero (S : Set ι) :
    IsDominantWeightOn S (0 : (ι → ℤ) × (ι → ℤ)) := fun _ _ ↦ le_rfl

/-- Positive non-vacuity witness for `Representation.IsDominantWeightOn` on a nonempty subset,
with distinct weight components `h.1 ≠ h.2`. -/
theorem exists_isDominantWeightOn {S : Set ι} (hS : S.Nonempty) :
    ∃ h : (ι → ℤ) × (ι → ℤ), h.1 ≠ h.2 ∧ IsDominantWeightOn S h := by
  obtain ⟨σ₀, _⟩ := hS
  exact ⟨(fun _ ↦ 1, fun _ ↦ 0), fun heq ↦ one_ne_zero (congrFun heq σ₀), fun _ _ ↦ zero_le_one⟩

/-- Negative non-tautology witness for `Representation.IsDominantWeightOn` on a nonempty subset. -/
theorem exists_not_isDominantWeightOn {S : Set ι} (hS : S.Nonempty) :
    ∃ h : (ι → ℤ) × (ι → ℤ), ¬ IsDominantWeightOn S h := by
  obtain ⟨σ₀, hσ₀⟩ := hS
  refine ⟨(fun _ ↦ 0, fun _ ↦ 1), fun hdom ↦ ?_⟩
  have hle : (1 : ℤ) ≤ 0 := hdom σ₀ hσ₀
  omega

/-- A Hodge--Tate weight profile `k : (ι → ℤ) × (ι → ℤ)` is **regular on** `S ⊆ ι` if
`k.1 σ < k.2 σ` for every `σ ∈ S`. -/
def IsRegularHTWeightOn (S : Set ι) (k : (ι → ℤ) × (ι → ℤ)) : Prop :=
  ∀ σ ∈ S, k.1 σ < k.2 σ

@[simp, grind =] lemma isRegularHTWeightOn_iff (S : Set ι) (k : (ι → ℤ) × (ι → ℤ)) :
    IsRegularHTWeightOn S k ↔ ∀ σ ∈ S, k.1 σ < k.2 σ := by rfl

/-- Regularity of a Hodge--Tate weight profile is anti-monotone in the subset. -/
lemma IsRegularHTWeightOn.mono {S₁ S₂ : Set ι} {k : (ι → ℤ) × (ι → ℤ)}
    (hreg : IsRegularHTWeightOn S₂ k) (hsub : S₁ ⊆ S₂) : IsRegularHTWeightOn S₁ k :=
  fun σ hσ ↦ hreg σ (hsub hσ)

/-- Every Hodge--Tate weight profile is vacuously regular on the empty set. -/
lemma isRegularHTWeightOn_empty (k : (ι → ℤ) × (ι → ℤ)) :
    IsRegularHTWeightOn (∅ : Set ι) k := fun _ hσ ↦ False.elim hσ

/-- Positive non-vacuity witness for `Representation.IsRegularHTWeightOn` on any subset `S ⊆ ι`. -/
theorem exists_isRegularHTWeightOn (S : Set ι) :
    ∃ k : (ι → ℤ) × (ι → ℤ), IsRegularHTWeightOn S k :=
  ⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ _ ↦ zero_lt_one⟩

/-- Negative non-tautology witness for `Representation.IsRegularHTWeightOn` on a nonempty subset. -/
theorem exists_not_isRegularHTWeightOn {S : Set ι} (hS : S.Nonempty) :
    ∃ k : (ι → ℤ) × (ι → ℤ), ¬ IsRegularHTWeightOn S k := by
  obtain ⟨σ₀, hσ₀⟩ := hS
  exact ⟨(fun _ ↦ 1, fun _ ↦ 1), fun hreg ↦ (lt_irrefl (1 : ℤ)) (hreg σ₀ hσ₀)⟩

/-- The **algebraic weight supported on `S`** associated to a Hodge--Tate weight profile `k`,
sending `σ ∈ S` to `(-k.1 σ, -k.2 σ + 1)` and `σ ∉ S` to `(0, 0)`. -/
noncomputable def algWeightOfHT (S : Set ι) (k : (ι → ℤ) × (ι → ℤ)) : (ι → ℤ) × (ι → ℤ) := by
  classical
  exact (fun σ ↦ if σ ∈ S then -k.1 σ else 0, fun σ ↦ if σ ∈ S then -k.2 σ + 1 else 0)

lemma algWeightOfHT_def (S : Set ι) (k : (ι → ℤ) × (ι → ℤ)) :
    algWeightOfHT S k =
      (fun σ ↦ @ite _ (σ ∈ S) (Classical.propDecidable _) (-k.1 σ) 0,
       fun σ ↦ @ite _ (σ ∈ S) (Classical.propDecidable _) (-k.2 σ + 1) 0) := by
  classical ext σ <;> simp [algWeightOfHT]

@[simp, grind =] lemma algWeightOfHT_fst_of_mem {S : Set ι} (k : (ι → ℤ) × (ι → ℤ))
    {σ : ι} (hσ : σ ∈ S) : (algWeightOfHT S k).1 σ = -k.1 σ := by
  classical simp [algWeightOfHT, hσ]

@[simp, grind =] lemma algWeightOfHT_snd_of_mem {S : Set ι} (k : (ι → ℤ) × (ι → ℤ))
    {σ : ι} (hσ : σ ∈ S) : (algWeightOfHT S k).2 σ = -k.2 σ + 1 := by
  classical simp [algWeightOfHT, hσ]

@[simp, grind =] lemma algWeightOfHT_fst_of_notMem {S : Set ι} (k : (ι → ℤ) × (ι → ℤ))
    {σ : ι} (hσ : σ ∉ S) : (algWeightOfHT S k).1 σ = 0 := by
  classical simp [algWeightOfHT, hσ]

@[simp, grind =] lemma algWeightOfHT_snd_of_notMem {S : Set ι} (k : (ι → ℤ) × (ι → ℤ))
    {σ : ι} (hσ : σ ∉ S) : (algWeightOfHT S k).2 σ = 0 := by
  classical simp [algWeightOfHT, hσ]

/-- The **diagonal weight shift** of `h : (ι → ℤ) × (ι → ℤ)` by `m : ι → ℤ`, adding `m σ` to both
components at every index `σ`. -/
def diagWeightShift (h : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ) : (ι → ℤ) × (ι → ℤ) :=
  (fun σ ↦ h.1 σ + m σ, fun σ ↦ h.2 σ + m σ)

lemma diagWeightShift_def (h : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ) :
    diagWeightShift h m = (fun σ ↦ h.1 σ + m σ, fun σ ↦ h.2 σ + m σ) := by rfl

@[simp, grind =] lemma diagWeightShift_fst (h : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ) (σ : ι) :
    (diagWeightShift h m).1 σ = h.1 σ + m σ := by rfl

@[simp, grind =] lemma diagWeightShift_snd (h : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ) (σ : ι) :
    (diagWeightShift h m).2 σ = h.2 σ + m σ := by rfl

@[simp] lemma diagWeightShift_zero (h : (ι → ℤ) × (ι → ℤ)) : diagWeightShift h 0 = h := by
  ext σ <;> simp

@[simp] lemma diagWeightShift_add (h : (ι → ℤ) × (ι → ℤ)) (m₁ m₂ : ι → ℤ) :
    diagWeightShift (diagWeightShift h m₁) m₂ = diagWeightShift h (m₁ + m₂) := by
  ext σ <;> simp [add_assoc]

/-- Diagonal weight shifts preserve dominance on every subset `S ⊆ ι`. -/
lemma isDominantWeightOn_diagWeightShift_iff (S : Set ι) (h : (ι → ℤ) × (ι → ℤ))
    (m : ι → ℤ) : IsDominantWeightOn S (diagWeightShift h m) ↔ IsDominantWeightOn S h := by
  simp [IsDominantWeightOn]

/-- For any subset `S ⊆ ι` and Hodge--Tate profile `k`, `algWeightOfHT S k` is dominant on `S`
if and only if `k` is regular on `S`. -/
theorem isDominantWeightOn_algWeightOfHT_iff (S : Set ι)
    (k : (ι → ℤ) × (ι → ℤ)) :
    IsDominantWeightOn S (algWeightOfHT S k) ↔ IsRegularHTWeightOn S k := by
  simp only [isDominantWeightOn_iff, isRegularHTWeightOn_iff]
  refine ⟨fun h σ hσ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · have h' := h σ hσ
    rw [algWeightOfHT_fst_of_mem k hσ, algWeightOfHT_snd_of_mem k hσ] at h'; omega
  · have h' := h σ hσ
    rw [algWeightOfHT_fst_of_mem k hσ, algWeightOfHT_snd_of_mem k hσ]; omega

end IntegralWeights

section CompanionReflection

variable {ι : Type*} [DecidableEq ι]

/-- The **companion reflection** of `h : (ι → ℤ) × (ι → ℤ)` at `τ : ι`, swapping `(h.1 τ, h.2 τ)`
and leaving all coordinates at `σ ≠ τ` unchanged. -/
def companionWeightRefl (τ : ι) (h : (ι → ℤ) × (ι → ℤ)) : (ι → ℤ) × (ι → ℤ) :=
  (fun σ ↦ if σ = τ then h.2 σ else h.1 σ, fun σ ↦ if σ = τ then h.1 σ else h.2 σ)

lemma companionWeightRefl_def (τ : ι) (h : (ι → ℤ) × (ι → ℤ)) :
    companionWeightRefl τ h =
      (fun σ ↦ if σ = τ then h.2 σ else h.1 σ, fun σ ↦ if σ = τ then h.1 σ else h.2 σ) := by rfl

@[simp, grind =] lemma companionWeightRefl_fst (τ : ι) (h : (ι → ℤ) × (ι → ℤ)) (σ : ι) :
    (companionWeightRefl τ h).1 σ = if σ = τ then h.2 σ else h.1 σ := by rfl

@[simp, grind =] lemma companionWeightRefl_snd (τ : ι) (h : (ι → ℤ) × (ι → ℤ)) (σ : ι) :
    (companionWeightRefl τ h).2 σ = if σ = τ then h.1 σ else h.2 σ := by rfl

@[simp, grind =] lemma companionWeightRefl_companionWeightRefl (τ : ι) (h : (ι → ℤ) × (ι → ℤ)) :
    companionWeightRefl τ (companionWeightRefl τ h) = h := by
  ext σ <;> by_cases hσ : σ = τ <;> simp [hσ]

/-- The **companion algebraic weight shift** of `w : (ι → ℤ) × (ι → ℤ)` at `τ : ι`, sending `τ` to
`(w.2 τ - 1, w.1 τ + 1)` and fixing all coordinates at `σ ≠ τ`. -/
def companionAlgWeightShift (τ : ι) (w : (ι → ℤ) × (ι → ℤ)) : (ι → ℤ) × (ι → ℤ) :=
  (fun σ ↦ if σ = τ then w.2 σ - 1 else w.1 σ, fun σ ↦ if σ = τ then w.1 σ + 1 else w.2 σ)

lemma companionAlgWeightShift_def (τ : ι) (w : (ι → ℤ) × (ι → ℤ)) :
    companionAlgWeightShift τ w =
      (fun σ ↦ if σ = τ then w.2 σ - 1 else w.1 σ,
       fun σ ↦ if σ = τ then w.1 σ + 1 else w.2 σ) := by rfl

@[simp, grind =] lemma companionAlgWeightShift_fst (τ : ι) (w : (ι → ℤ) × (ι → ℤ)) (σ : ι) :
    (companionAlgWeightShift τ w).1 σ = if σ = τ then w.2 σ - 1 else w.1 σ := by rfl

@[simp, grind =] lemma companionAlgWeightShift_snd (τ : ι) (w : (ι → ℤ) × (ι → ℤ)) (σ : ι) :
    (companionAlgWeightShift τ w).2 σ = if σ = τ then w.1 σ + 1 else w.2 σ := by rfl

@[simp, grind =] lemma companionAlgWeightShift_companionAlgWeightShift (τ : ι)
    (w : (ι → ℤ) × (ι → ℤ)) : companionAlgWeightShift τ (companionAlgWeightShift τ w) = w := by
  ext σ <;> by_cases hσ : σ = τ <;> simp [hσ]

/-- For `τ ∈ S`, applying `algWeightOfHT S` to `companionWeightRefl τ k` coincides with the
companion algebraic weight shift of `algWeightOfHT S k` at `τ`. -/
@[simp, grind =] theorem algWeightOfHT_companionWeightRefl {S : Set ι} (k : (ι → ℤ) × (ι → ℤ))
    {τ : ι} (hτ : τ ∈ S) :
    algWeightOfHT S (companionWeightRefl τ k) = companionAlgWeightShift τ (algWeightOfHT S k) := by
  ext σ
  · by_cases hστ : σ = τ
    · subst hστ; simp [hτ]
    · by_cases hσS : σ ∈ S <;> simp [hστ, hσS]
  · by_cases hστ : σ = τ
    · subst hστ; simp [hτ]
    · by_cases hσS : σ ∈ S <;> simp [hστ, hσS]

end CompanionReflection

/-! ### Multi-embedding determinant characters -/

section DeterminantCharacters

variable {ι K E : Type*} [CommRing K] [CommRing E]

/-- The **multi-embedding determinant character** $\det^{m_S} : \mathrm{GL}_2(K) \to E^\times$
sending $g \mapsto \prod_{\sigma \in S} \sigma(\det g)^{m_\sigma}$. -/
def algDetChar (emb : ι → (K →+* E)) (S : Finset ι) (m : ι → ℤ) : GL (Fin 2) K →* Eˣ where
  toFun g := ∏ σ ∈ S, Units.map (emb σ).toMonoidHom (Matrix.GeneralLinearGroup.det g) ^ m σ
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, mul_zpow, Finset.prod_mul_distrib]

@[simp, grind =] lemma algDetChar_apply (emb : ι → (K →+* E)) (S : Finset ι) (m : ι → ℤ)
    (g : GL (Fin 2) K) : algDetChar emb S m g =
      ∏ σ ∈ S, Units.map (emb σ).toMonoidHom (Matrix.GeneralLinearGroup.det g) ^ m σ := by rfl

@[simp, grind =] lemma algDetChar_zero (emb : ι → (K →+* E)) (S : Finset ι) :
    algDetChar emb S 0 = 1 := by ext; simp

@[simp] lemma algDetChar_empty (emb : ι → (K →+* E)) (m : ι → ℤ) : algDetChar emb ∅ m = 1 := by
  ext; simp

@[simp, grind =] lemma algDetChar_add (emb : ι → (K →+* E)) (S : Finset ι) (m₁ m₂ : ι → ℤ) :
    algDetChar emb S (m₁ + m₂) = algDetChar emb S m₁ * algDetChar emb S m₂ := by
  ext; simp [zpow_add, Finset.prod_mul_distrib]

@[simp, grind =] lemma algDetChar_neg (emb : ι → (K →+* E)) (S : Finset ι) (m : ι → ℤ) :
    algDetChar emb S (-m) = (algDetChar emb S m)⁻¹ := by
  ext; simp [zpow_neg, Finset.prod_inv_distrib]

/-- On a disjoint union `S₁ ∪ S₂` of finite index sets, the multi-embedding determinant character
factors as the product `algDetChar emb S₁ m * algDetChar emb S₂ m`. -/
lemma algDetChar_union {S₁ S₂ : Finset ι} [DecidableEq ι] (hdisj : Disjoint S₁ S₂)
    (emb : ι → (K →+* E)) (m : ι → ℤ) :
    algDetChar emb (S₁ ∪ S₂) m = algDetChar emb S₁ m * algDetChar emb S₂ m := by
  ext; simp [Finset.prod_union hdisj]

end DeterminantCharacters

end Representation
