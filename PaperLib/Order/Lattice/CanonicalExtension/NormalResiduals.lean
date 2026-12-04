module

public import PaperLib.Order.Lattice.CanonicalExtension.NormalOps

/-!
# Induced Complete Residuals and Preservation of Residuation on Canonical Extensions

This module constructs the four induced complete residuals (`sigmaResPos`, `sigmaResNeg`,
`piResPos`, `piResNeg`) of `sigmaExt` and `piExt` in every covariant and contravariant coordinate
of a normal `n`-ary bounded-lattice operation on `Order.CanonicalExtension L`, proves their
adjunction and Galois characterizations, lifts all four types of residuation and Galois pairs from
`L` to `Order.CanonicalExtension L`, and identifies the induced residuals with canonical extensions
of primitive residuals whenever the latter exist on `L`.

## Main declarations

- `Order.CanonicalExtension.sigmaResPos`, `Order.CanonicalExtension.sigmaResNeg`,
  `Order.CanonicalExtension.piResPos`, `Order.CanonicalExtension.piResNeg`: induced complete
  residuals of `sigmaExt` and `piExt` in covariant and contravariant coordinates.
- `Order.CanonicalExtension.sigmaExt_le_iff_le_sigmaResPos`,
  `Order.CanonicalExtension.sigmaExt_le_iff_sigmaResNeg_le`,
  `Order.CanonicalExtension.le_piExt_iff_piResPos_le`,
  `Order.CanonicalExtension.le_piExt_iff_le_piResNeg`: adjunction and Galois characterizations.
- `Order.CanonicalExtension.sigmaExt_le_iff_le_piExt`,
  `Order.CanonicalExtension.le_piExt_iff_sigmaExt_le`,
  `Order.CanonicalExtension.sigmaExt_le_iff_sigmaExt_le`,
  `Order.CanonicalExtension.le_piExt_iff_le_piExt`: preservation of covariant residuation,
  dual-Galois, and Galois pairs under canonical extension.
- `Order.CanonicalExtension.sigmaResPos_eq_piExt`,
  `Order.CanonicalExtension.piResPos_eq_sigmaExt`,
  `Order.CanonicalExtension.sigmaResNeg_eq_sigmaExt`,
  `Order.CanonicalExtension.piResNeg_eq_piExt`: identification of induced residuals with canonical
  extensions of primitive residuals.

## Axioms

All results are proved under standard Lean axioms.
-/

public section

universe u

namespace Order.CanonicalExtension

section PreorderResiduals

variable {L : Type u} [Preorder L]

/-! ### Induced complete residuals -/

/-- Induced right residual of `sigmaExt ε f` in a covariant coordinate `k` (`ε k = true`). -/
def sigmaResPos {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) (k : Fin n)
    (v : Fin n → CanonicalExtension L) (y : CanonicalExtension L) : CanonicalExtension L :=
  ⨆ (x : CanonicalExtension L) (_ : sigmaExt ε f (Function.update v k x) ≤ y), x

/-- Definitional unfolding of `Order.CanonicalExtension.sigmaResPos`. -/
theorem sigmaResPos_def {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) (k : Fin n) :
    sigmaResPos ε f k = fun v y ↦
      ⨆ (x : CanonicalExtension L) (_ : sigmaExt ε f (Function.update v k x) ≤ y), x := by rfl

/-- Evaluation of `Order.CanonicalExtension.sigmaResPos`. -/
@[simp]
theorem sigmaResPos_apply {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) (k : Fin n)
    (v : Fin n → CanonicalExtension L) (y : CanonicalExtension L) :
    sigmaResPos ε f k v y =
      ⨆ (x : CanonicalExtension L) (_ : sigmaExt ε f (Function.update v k x) ≤ y), x := by rfl

/-- Induced dual-Galois residual of `sigmaExt ε f` in a contravariant coordinate `k`. -/
def sigmaResNeg {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) (k : Fin n)
    (v : Fin n → CanonicalExtension L) (y : CanonicalExtension L) : CanonicalExtension L :=
  ⨅ (x : CanonicalExtension L) (_ : sigmaExt ε f (Function.update v k x) ≤ y), x

/-- Definitional unfolding of `Order.CanonicalExtension.sigmaResNeg`. -/
theorem sigmaResNeg_def {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) (k : Fin n) :
    sigmaResNeg ε f k = fun v y ↦
      ⨅ (x : CanonicalExtension L) (_ : sigmaExt ε f (Function.update v k x) ≤ y), x := by rfl

/-- Evaluation of `Order.CanonicalExtension.sigmaResNeg`. -/
@[simp]
theorem sigmaResNeg_apply {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) (k : Fin n)
    (v : Fin n → CanonicalExtension L) (y : CanonicalExtension L) :
    sigmaResNeg ε f k v y =
      ⨅ (x : CanonicalExtension L) (_ : sigmaExt ε f (Function.update v k x) ≤ y), x := by rfl

/-- Induced left residual of `piExt ε g` in a covariant coordinate `k` (`ε k = true`). -/
def piResPos {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) (k : Fin n)
    (v : Fin n → CanonicalExtension L) (y : CanonicalExtension L) : CanonicalExtension L :=
  ⨅ (x : CanonicalExtension L) (_ : y ≤ piExt ε g (Function.update v k x)), x

/-- Definitional unfolding of `Order.CanonicalExtension.piResPos`. -/
theorem piResPos_def {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) (k : Fin n) :
    piResPos ε g k = fun v y ↦
      ⨅ (x : CanonicalExtension L) (_ : y ≤ piExt ε g (Function.update v k x)), x := by rfl

/-- Evaluation of `Order.CanonicalExtension.piResPos`. -/
@[simp]
theorem piResPos_apply {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) (k : Fin n)
    (v : Fin n → CanonicalExtension L) (y : CanonicalExtension L) :
    piResPos ε g k v y =
      ⨅ (x : CanonicalExtension L) (_ : y ≤ piExt ε g (Function.update v k x)), x := by rfl

/-- Induced Galois residual of `piExt ε g` in a contravariant coordinate `k`. -/
def piResNeg {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) (k : Fin n)
    (v : Fin n → CanonicalExtension L) (y : CanonicalExtension L) : CanonicalExtension L :=
  ⨆ (x : CanonicalExtension L) (_ : y ≤ piExt ε g (Function.update v k x)), x

/-- Definitional unfolding of `Order.CanonicalExtension.piResNeg`. -/
theorem piResNeg_def {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) (k : Fin n) :
    piResNeg ε g k = fun v y ↦
      ⨆ (x : CanonicalExtension L) (_ : y ≤ piExt ε g (Function.update v k x)), x := by rfl

/-- Evaluation of `Order.CanonicalExtension.piResNeg`. -/
@[simp]
theorem piResNeg_apply {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) (k : Fin n)
    (v : Fin n → CanonicalExtension L) (y : CanonicalExtension L) :
    piResNeg ε g k v y =
      ⨆ (x : CanonicalExtension L) (_ : y ≤ piExt ε g (Function.update v k x)), x := by rfl

end PreorderResiduals

section Residuals

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- Adjunction characterization of `sigmaResPos` in a covariant coordinate. -/
theorem sigmaExt_le_iff_le_sigmaResPos {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) {k : Fin n} (hk : ε k = true)
    (v : Fin n → CanonicalExtension L) (x y : CanonicalExtension L) :
    sigmaExt ε f (Function.update v k x) ≤ y ↔ x ≤ sigmaResPos ε f k v y := by
  rw [sigmaResPos_apply]
  constructor
  · intro h
    exact le_iSup₂ (f := fun z (_ : sigmaExt ε f (Function.update v k z) ≤ y) ↦ z) x h
  · intro h
    calc sigmaExt ε f (Function.update v k x)
        ≤ sigmaExt ε f (Function.update v k
            (⨆ z, ⨆ (_ : sigmaExt ε f (Function.update v k z) ≤ y), z)) :=
          isOrderType_iff.mp (sigmaExt_isOrderType ε f) _ _ fun i ↦ by
            by_cases hik : i = k
            · subst hik; simp [hk, h]
            · simp [Function.update_of_ne hik]
      _ = ⨆ z, sigmaExt ε f
            (Function.update v k (⨆ (_ : sigmaExt ε f (Function.update v k z) ≤ y), z)) :=
          sigmaExt_iSup_pos hf hk v _
      _ = ⨆ z, ⨆ (_ : sigmaExt ε f (Function.update v k z) ≤ y),
            sigmaExt ε f (Function.update v k z) := by
          congr 1; funext z; exact sigmaExt_iSup_pos hf hk v _
      _ ≤ y := iSup₂_le fun _ hz ↦ hz

/-- Dual-Galois characterization of `sigmaResNeg` in a contravariant coordinate. -/
theorem sigmaExt_le_iff_sigmaResNeg_le {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) {k : Fin n} (hk : ε k = false)
    (v : Fin n → CanonicalExtension L) (x y : CanonicalExtension L) :
    sigmaExt ε f (Function.update v k x) ≤ y ↔ sigmaResNeg ε f k v y ≤ x := by
  rw [sigmaResNeg_apply]
  constructor
  · intro h
    exact iInf₂_le (f := fun z (_ : sigmaExt ε f (Function.update v k z) ≤ y) ↦ z) x h
  · intro h
    calc sigmaExt ε f (Function.update v k x)
        ≤ sigmaExt ε f (Function.update v k
            (⨅ z, ⨅ (_ : sigmaExt ε f (Function.update v k z) ≤ y), z)) :=
          isOrderType_iff.mp (sigmaExt_isOrderType ε f) _ _ fun i ↦ by
            by_cases hik : i = k
            · subst hik; simp [hk, h]
            · simp [Function.update_of_ne hik]
      _ = ⨆ z, sigmaExt ε f
            (Function.update v k (⨅ (_ : sigmaExt ε f (Function.update v k z) ≤ y), z)) :=
          sigmaExt_iInf_neg hf hk v _
      _ = ⨆ z, ⨆ (_ : sigmaExt ε f (Function.update v k z) ≤ y),
            sigmaExt ε f (Function.update v k z) := by
          congr 1; funext z; exact sigmaExt_iInf_neg hf hk v _
      _ ≤ y := iSup₂_le fun _ hz ↦ hz

/-- Adjunction characterization of `piResPos` in a covariant coordinate. -/
theorem le_piExt_iff_piResPos_le {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) {k : Fin n} (hk : ε k = true)
    (v : Fin n → CanonicalExtension L) (x y : CanonicalExtension L) :
    y ≤ piExt ε g (Function.update v k x) ↔ piResPos ε g k v y ≤ x := by
  rw [piResPos_apply]
  constructor
  · intro h
    exact iInf₂_le (f := fun z (_ : y ≤ piExt ε g (Function.update v k z)) ↦ z) x h
  · intro h
    calc y ≤ ⨅ z, ⨅ (_ : y ≤ piExt ε g (Function.update v k z)),
            piExt ε g (Function.update v k z) := le_iInf₂ fun _ hz ↦ hz
      _ = ⨅ z, piExt ε g
            (Function.update v k (⨅ (_ : y ≤ piExt ε g (Function.update v k z)), z)) := by
          congr 1; funext z; exact (piExt_iInf_pos hg hk v _).symm
      _ = piExt ε g (Function.update v k
            (⨅ z, ⨅ (_ : y ≤ piExt ε g (Function.update v k z)), z)) :=
          (piExt_iInf_pos hg hk v _).symm
      _ ≤ piExt ε g (Function.update v k x) :=
          isOrderType_iff.mp (piExt_isOrderType ε g) _ _ fun i ↦ by
            by_cases hik : i = k
            · subst hik; simp [hk, h]
            · simp [Function.update_of_ne hik]

/-- Galois characterization of `piResNeg` in a contravariant coordinate. -/
theorem le_piExt_iff_le_piResNeg {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) {k : Fin n} (hk : ε k = false)
    (v : Fin n → CanonicalExtension L) (x y : CanonicalExtension L) :
    y ≤ piExt ε g (Function.update v k x) ↔ x ≤ piResNeg ε g k v y := by
  rw [piResNeg_apply]
  constructor
  · intro h
    exact le_iSup₂ (f := fun z (_ : y ≤ piExt ε g (Function.update v k z)) ↦ z) x h
  · intro h
    calc y ≤ ⨅ z, ⨅ (_ : y ≤ piExt ε g (Function.update v k z)),
            piExt ε g (Function.update v k z) := le_iInf₂ fun _ hz ↦ hz
      _ = ⨅ z, piExt ε g
            (Function.update v k (⨆ (_ : y ≤ piExt ε g (Function.update v k z)), z)) := by
          congr 1; funext z; exact (piExt_iSup_neg hg hk v _).symm
      _ = piExt ε g (Function.update v k
            (⨆ z, ⨆ (_ : y ≤ piExt ε g (Function.update v k z)), z)) :=
          (piExt_iSup_neg hg hk v _).symm
      _ ≤ piExt ε g (Function.update v k x) :=
          isOrderType_iff.mp (piExt_isOrderType ε g) _ _ fun i ↦ by
            by_cases hik : i = k
            · subst hik; simp [hk, h]
            · simp [Function.update_of_ne hik]

/-! ### Preservation of residuation and Galois pairs under canonical extension -/

/-- Preservation of covariant residuation `f ⊣ g` (`ε_f k = true`, `ε_g k = true`, and opposite
variances in all other coordinates) from `L` to `CanonicalExtension L`. -/
theorem sigmaExt_le_iff_le_piExt {n : ℕ} {ε_f ε_g : Fin n → Bool}
    {f g : (Fin n → L) → L} (hf : IsOrderType ε_f f) (hg : IsOrderType ε_g g)
    {k : Fin n} (hkf : ε_f k = true) (hkg : ε_g k = true)
    (hne : ∀ i ≠ k, ε_g i = !(ε_f i))
    (hres : ∀ (a : Fin n → L) (x y : L),
      f (Function.update a k x) ≤ y ↔ x ≤ g (Function.update a k y))
    (v : Fin n → CanonicalExtension L) (X Y : CanonicalExtension L) :
    sigmaExt ε_f f (Function.update v k X) ≤ Y ↔
      X ≤ piExt ε_g g (Function.update v k Y) := by
  constructor
  · intro h
    rw [le_piExt_iff]
    intro F I hFI
    rw [le_iff_forall_isClosed_le]
    rintro _ ⟨G, rfl⟩ hG
    have hle : sigmaExtClosed ε_f f (Function.update F k G) I ≤ openOfIdeal (I k) := by
      have hYk : Y ≤ openOfIdeal (I k) := by simpa [hkg] using hFI k
      refine le_trans (sigmaExtClosed_le_sigmaExt ?_) (h.trans hYk)
      intro i
      by_cases hik : i = k
      · subst hik; simp [hkf, hG]
      · have hi := hFI i
        simp only [Function.update_of_ne hik, hne i hik] at hi ⊢
        cases hε : ε_f i <;> simpa [hε] using hi
    obtain ⟨a, ha, hfa⟩ := (sigmaExtClosed_le_openOfIdeal_iff hf _ _ _).mp hle
    refine (closedOfFilter_le_piExtOpen_iff hg F I G).mpr ⟨Function.update a k (f a), ?_, ?_⟩
    · intro i
      by_cases hik : i = k
      · subst hik; simp [hkg, hfa]
      · have hi := ha i
        simp only [Function.update_of_ne hik, hne i hik] at hi ⊢
        cases hε : ε_f i <;> simpa [hε] using hi
    · have hak : a k ∈ G := by simpa [hkf] using ha k
      have hle' : a k ≤ g (Function.update a k (f a)) := (hres a (a k) (f a)).mp (by simp)
      exact G.mem_of_le hle' hak
  · intro h
    rw [sigmaExt_le_iff]
    intro F I hFI
    rw [le_iff_forall_le_isOpen]
    rintro _ ⟨J, rfl⟩ hJ
    have hle : closedOfFilter (F k) ≤ piExtOpen ε_g g F (Function.update I k J) := by
      have hXk : closedOfFilter (F k) ≤ X := by simpa [hkf] using hFI k
      refine (hXk.trans h).trans (piExt_le_piExtOpen ?_)
      intro i
      by_cases hik : i = k
      · subst hik; simp [hkg, hJ]
      · have hi := hFI i
        simp only [Function.update_of_ne hik, hne i hik] at hi ⊢
        cases hε : ε_f i <;> simpa [hε] using hi
    obtain ⟨b, hb, hgb⟩ := (closedOfFilter_le_piExtOpen_iff hg _ _ _).mp hle
    refine (sigmaExtClosed_le_openOfIdeal_iff hf F I J).mpr ⟨Function.update b k (g b), ?_, ?_⟩
    · intro i
      by_cases hik : i = k
      · subst hik; simp [hkf, hgb]
      · have hi := hb i
        simp only [Function.update_of_ne hik, hne i hik] at hi ⊢
        cases hε : ε_f i <;> simpa [hε] using hi
    · have hbk : b k ∈ J := by simpa [hkg] using hb k
      have hle' : f (Function.update b k (g b)) ≤ b k := (hres b (g b) (b k)).mpr (by simp)
      exact J.lower hle' hbk

/-- Symmetric view of covariant residuation from the right adjoint `g`. -/
theorem le_piExt_iff_sigmaExt_le {n : ℕ} {ε_g ε_f : Fin n → Bool}
    {g f : (Fin n → L) → L} (hg : IsOrderType ε_g g) (hf : IsOrderType ε_f f)
    {k : Fin n} (hkg : ε_g k = true) (hkf : ε_f k = true)
    (hne : ∀ i ≠ k, ε_f i = !(ε_g i))
    (hres : ∀ (a : Fin n → L) (x y : L),
      x ≤ g (Function.update a k y) ↔ f (Function.update a k x) ≤ y)
    (v : Fin n → CanonicalExtension L) (X Y : CanonicalExtension L) :
    X ≤ piExt ε_g g (Function.update v k Y) ↔
      sigmaExt ε_f f (Function.update v k X) ≤ Y :=
  (sigmaExt_le_iff_le_piExt hf hg hkf hkg
    (fun i hi ↦ by rw [hne i hi, Bool.not_not])
    (fun a x y ↦ (hres a x y).symm) v X Y).symm

/-- Preservation of dual-Galois pairs `(f₁, f₂)` in a contravariant coordinate `k`
(`ε k = false`) from `L` to `CanonicalExtension L`. -/
theorem sigmaExt_le_iff_sigmaExt_le {n : ℕ} {ε : Fin n → Bool}
    {f₁ f₂ : (Fin n → L) → L} (hf₁ : IsOrderType ε f₁) (hf₂ : IsOrderType ε f₂)
    {k : Fin n} (hk : ε k = false)
    (hgal : ∀ (a : Fin n → L) (x y : L),
      f₁ (Function.update a k x) ≤ y ↔ f₂ (Function.update a k y) ≤ x)
    (v : Fin n → CanonicalExtension L) (X Y : CanonicalExtension L) :
    sigmaExt ε f₁ (Function.update v k X) ≤ Y ↔
      sigmaExt ε f₂ (Function.update v k Y) ≤ X := by
  have imp : ∀ {p₁ p₂ : (Fin n → L) → L}, IsOrderType ε p₁ → IsOrderType ε p₂ →
      (∀ (a : Fin n → L) (x y : L),
        p₁ (Function.update a k x) ≤ y ↔ p₂ (Function.update a k y) ≤ x) →
      ∀ {A B : CanonicalExtension L},
        sigmaExt ε p₁ (Function.update v k A) ≤ B →
        sigmaExt ε p₂ (Function.update v k B) ≤ A := by
    intro p₁ p₂ hp₁ hp₂ hpg A B h
    rw [sigmaExt_le_iff]
    intro F I hFI
    rw [le_iff_forall_le_isOpen]
    rintro _ ⟨J, rfl⟩ hJ
    have hle : sigmaExtClosed ε p₁ F (Function.update I k J) ≤ openOfIdeal (I k) := by
      have hBk : B ≤ openOfIdeal (I k) := by simpa [hk] using hFI k
      refine le_trans (sigmaExtClosed_le_sigmaExt ?_) (h.trans hBk)
      intro i
      by_cases hik : i = k
      · subst hik; simp [hk, hJ]
      · have hi := hFI i; simpa [Function.update_of_ne hik] using hi
    obtain ⟨a, ha, hp₁a⟩ := (sigmaExtClosed_le_openOfIdeal_iff hp₁ _ _ _).mp hle
    refine (sigmaExtClosed_le_openOfIdeal_iff hp₂ F I J).mpr ⟨Function.update a k (p₁ a), ?_, ?_⟩
    · intro i
      by_cases hik : i = k
      · subst hik; simp [hk, hp₁a]
      · simpa [Function.update_of_ne hik] using ha i
    · have hak : a k ∈ J := by simpa [hk] using ha k
      exact J.lower ((hpg a (a k) (p₁ a)).mp (by simp)) hak
  exact ⟨imp hf₁ hf₂ hgal, imp hf₂ hf₁ (fun a x y ↦ (hgal a y x).symm)⟩

/-- Preservation of Galois pairs `(g₁, g₂)` in a contravariant coordinate `k`
(`ε k = false`) from `L` to `CanonicalExtension L`. -/
theorem le_piExt_iff_le_piExt {n : ℕ} {ε : Fin n → Bool}
    {g₁ g₂ : (Fin n → L) → L} (hg₁ : IsOrderType ε g₁) (hg₂ : IsOrderType ε g₂)
    {k : Fin n} (hk : ε k = false)
    (hgal : ∀ (a : Fin n → L) (x y : L),
      y ≤ g₁ (Function.update a k x) ↔ x ≤ g₂ (Function.update a k y))
    (v : Fin n → CanonicalExtension L) (X Y : CanonicalExtension L) :
    Y ≤ piExt ε g₁ (Function.update v k X) ↔
      X ≤ piExt ε g₂ (Function.update v k Y) := by
  have imp : ∀ {q₁ q₂ : (Fin n → L) → L}, IsOrderType ε q₁ → IsOrderType ε q₂ →
      (∀ (a : Fin n → L) (x y : L),
        y ≤ q₁ (Function.update a k x) ↔ x ≤ q₂ (Function.update a k y)) →
      ∀ {A B : CanonicalExtension L},
        B ≤ piExt ε q₁ (Function.update v k A) →
        A ≤ piExt ε q₂ (Function.update v k B) := by
    intro q₁ q₂ hq₁ hq₂ hqg A B h
    rw [le_piExt_iff]
    intro F I hFI
    rw [le_iff_forall_isClosed_le]
    rintro _ ⟨G, rfl⟩ hG
    have hle : closedOfFilter (F k) ≤ piExtOpen ε q₁ (Function.update F k G) I := by
      have hBk : closedOfFilter (F k) ≤ B := by simpa [hk] using hFI k
      refine (hBk.trans h).trans (piExt_le_piExtOpen ?_)
      intro i
      by_cases hik : i = k
      · subst hik; simp [hk, hG]
      · have hi := hFI i; simpa [Function.update_of_ne hik] using hi
    obtain ⟨a, ha, hq₁a⟩ := (closedOfFilter_le_piExtOpen_iff hq₁ _ _ _).mp hle
    refine (closedOfFilter_le_piExtOpen_iff hq₂ F I G).mpr ⟨Function.update a k (q₁ a), ?_, ?_⟩
    · intro i
      by_cases hik : i = k
      · subst hik; simp [hk, hq₁a]
      · simpa [Function.update_of_ne hik] using ha i
    · have hak : a k ∈ G := by simpa [hk] using ha k
      exact G.mem_of_le ((hqg a (a k) (q₁ a)).mp (by simp)) hak
  exact ⟨imp hg₁ hg₂ hgal, imp hg₂ hg₁ (fun a x y ↦ (hgal a y x).symm)⟩

/-! ### Uniqueness identifications with primitive residuals -/

/-- Uniqueness identification of `sigmaResPos` with `piExt` when `f ⊣ g` on `L`. -/
theorem sigmaResPos_eq_piExt {n : ℕ} {ε_f ε_g : Fin n → Bool}
    {f g : (Fin n → L) → L} (hf : IsNormalF ε_f f) (hg : IsOrderType ε_g g)
    {k : Fin n} (hkf : ε_f k = true) (hkg : ε_g k = true)
    (hne : ∀ i ≠ k, ε_g i = !(ε_f i))
    (hres : ∀ (a : Fin n → L) (x y : L),
      f (Function.update a k x) ≤ y ↔ x ≤ g (Function.update a k y))
    (v : Fin n → CanonicalExtension L) (Y : CanonicalExtension L) :
    sigmaResPos ε_f f k v Y = piExt ε_g g (Function.update v k Y) := by
  refine le_antisymm ?_ ?_
  · rw [← sigmaExt_le_iff_le_piExt hf.isOrderType hg hkf hkg hne hres]
    exact (sigmaExt_le_iff_le_sigmaResPos hf hkf v _ Y).mpr le_rfl
  · rw [← sigmaExt_le_iff_le_sigmaResPos hf hkf]
    exact (sigmaExt_le_iff_le_piExt hf.isOrderType hg hkf hkg hne hres v _ Y).mpr le_rfl

/-- Uniqueness identification of `piResPos` with `sigmaExt` when `f ⊣ g` on `L`. -/
theorem piResPos_eq_sigmaExt {n : ℕ} {ε_g ε_f : Fin n → Bool}
    {g f : (Fin n → L) → L} (hg : IsNormalG ε_g g) (hf : IsOrderType ε_f f)
    {k : Fin n} (hkg : ε_g k = true) (hkf : ε_f k = true)
    (hne : ∀ i ≠ k, ε_f i = !(ε_g i))
    (hres : ∀ (a : Fin n → L) (x y : L),
      x ≤ g (Function.update a k y) ↔ f (Function.update a k x) ≤ y)
    (v : Fin n → CanonicalExtension L) (X : CanonicalExtension L) :
    piResPos ε_g g k v X = sigmaExt ε_f f (Function.update v k X) := by
  refine le_antisymm ?_ ?_
  · rw [← le_piExt_iff_piResPos_le hg hkg]
    exact (le_piExt_iff_sigmaExt_le hg.isOrderType hf hkg hkf hne hres v X _).mpr le_rfl
  · rw [← le_piExt_iff_sigmaExt_le hg.isOrderType hf hkg hkf hne hres]
    exact (le_piExt_iff_piResPos_le hg hkg v _ X).mpr le_rfl

/-- Uniqueness identification of `sigmaResNeg` with `sigmaExt f₂` for a dual-Galois pair. -/
theorem sigmaResNeg_eq_sigmaExt {n : ℕ} {ε : Fin n → Bool}
    {f₁ f₂ : (Fin n → L) → L} (hf₁ : IsNormalF ε f₁) (hf₂ : IsOrderType ε f₂)
    {k : Fin n} (hk : ε k = false)
    (hgal : ∀ (a : Fin n → L) (x y : L),
      f₁ (Function.update a k x) ≤ y ↔ f₂ (Function.update a k y) ≤ x)
    (v : Fin n → CanonicalExtension L) (Y : CanonicalExtension L) :
    sigmaResNeg ε f₁ k v Y = sigmaExt ε f₂ (Function.update v k Y) := by
  refine le_antisymm ?_ ?_
  · rw [← sigmaExt_le_iff_sigmaResNeg_le hf₁ hk]
    exact (sigmaExt_le_iff_sigmaExt_le hf₁.isOrderType hf₂ hk hgal v _ Y).mpr le_rfl
  · rw [← sigmaExt_le_iff_sigmaExt_le hf₁.isOrderType hf₂ hk hgal]
    exact (sigmaExt_le_iff_sigmaResNeg_le hf₁ hk v _ Y).mpr le_rfl

/-- Uniqueness identification of `piResNeg` with `piExt g₂` for a Galois pair. -/
theorem piResNeg_eq_piExt {n : ℕ} {ε : Fin n → Bool}
    {g₁ g₂ : (Fin n → L) → L} (hg₁ : IsNormalG ε g₁) (hg₂ : IsOrderType ε g₂)
    {k : Fin n} (hk : ε k = false)
    (hgal : ∀ (a : Fin n → L) (x y : L),
      y ≤ g₁ (Function.update a k x) ↔ x ≤ g₂ (Function.update a k y))
    (v : Fin n → CanonicalExtension L) (Y : CanonicalExtension L) :
    piResNeg ε g₁ k v Y = piExt ε g₂ (Function.update v k Y) := by
  refine le_antisymm ?_ ?_
  · rw [← le_piExt_iff_le_piExt hg₁.isOrderType hg₂ hk hgal]
    exact (le_piExt_iff_le_piResNeg hg₁ hk v _ Y).mpr le_rfl
  · rw [← le_piExt_iff_le_piResNeg hg₁ hk]
    exact (le_piExt_iff_le_piExt hg₁.isOrderType hg₂ hk hgal v _ Y).mpr le_rfl

end Residuals

end Order.CanonicalExtension
