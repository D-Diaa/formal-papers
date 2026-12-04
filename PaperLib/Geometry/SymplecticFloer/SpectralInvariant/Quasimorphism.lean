module

public import Mathlib.Analysis.Subadditive

import Mathlib.Algebra.Order.Group.Pointwise.Bounds

/-!
# Entov--Polterovich Spectral Homogenization, Quasimorphisms, and Superheavy Subsets

This module develops Fekete homogenization of subadditive group functionals into
Calabi--Entov--Polterovich homogeneous quasimorphisms, and heavy and superheavy subsets for partial
symplectic quasi-states on bounded functions, together with `[Nontrivial]` separating witnesses.

## Main declarations

- `TauCeti.Floer.spectralHomogenization`, `TauCeti.Floer.apply_one_nonneg_of_subadditive`,
  `TauCeti.Floer.tendsto_spectralHomogenization`, `TauCeti.Floer.nonneg_of_add_inv_le`,
  `TauCeti.Floer.spectralHomogenization_pow`, `TauCeti.Floer.spectralHomogenization_conj`,
  `Commute.spectralHomogenization_mul_le`, `TauCeti.Floer.spectralHomogenization_inv`,
  `TauCeti.Floer.spectralHomogenization_zpow`, `Commute.spectralHomogenization_mul`,
  `TauCeti.Floer.abs_spectralHomogenization_mul_sub_le`:
  Fekete homogenization and Entov--Polterovich quasimorphism laws.
- `TauCeti.Floer.IsHeavy`, `TauCeti.Floer.IsSuperheavy`,
  `TauCeti.Floer.isSuperheavy_iff_eq_zero_of_nonneg`,
  `TauCeti.Floer.isHeavy_iff_eq_zero_of_nonpos`,
  `TauCeti.Floer.zero_le_add_apply_neg_of_subadditive`, `TauCeti.Floer.IsSuperheavy.isHeavy`,
  `TauCeti.Floer.IsSuperheavy.inter_nonempty_of_isHeavy`,
  `TauCeti.Floer.IsSuperheavy.inter_nonempty`:
  heavy/superheavy vanishing criteria, duality, and Entov--Polterovich intersection.
- `TauCeti.Floer.shiftedIntSubadditive`,
  `TauCeti.Floer.spectralHomogenization_shiftedIntSubadditive`,
  `TauCeti.Floer.finTwoMaxQuasiState`, `TauCeti.Floer.finTwo_heavy_superheavy_witnesses`:
  separating witnesses.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti.Floer

section SpectralHomogenizationMonoid

/-- The **asymptotic spectral homogenization** $\mu_{\sigma}(g) = \inf_{k \ge 1} \sigma(g^k) / k$
of $\sigma \colon G \to \mathbb{R}$ on a monoid $G$. -/
def spectralHomogenization {G : Type*} [Monoid G] (σ : G → ℝ) (g : G) : ℝ :=
  sInf (range fun k : ℕ+ ↦ σ (g ^ (k : ℕ)) / (k : ℝ))

/-- Definitional characterization of `spectralHomogenization`. -/
theorem spectralHomogenization_def {G : Type*} [Monoid G] (σ : G → ℝ) (g : G) :
    spectralHomogenization σ g = sInf (range fun k : ℕ+ ↦ σ (g ^ (k : ℕ)) / (k : ℝ)) := by rfl

/-- Spectral homogenization of the identically zero function is zero. -/
@[simp, grind =]
theorem spectralHomogenization_zero_fun {G : Type*} [Monoid G] (g : G) :
    spectralHomogenization (0 : G → ℝ) g = 0 := by
  simp [spectralHomogenization_def, range_const]

/-- For subadditive $\sigma \colon G \to \mathbb{R}$ on a monoid, $n \mapsto \sigma(g^n)$ is
`Subadditive`. -/
theorem subadditive_pow_comp {G : Type*} [Monoid G] {σ : G → ℝ}
    (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h) (g : G) :
    Subadditive (fun n : ℕ ↦ σ (g ^ n)) :=
  fun m n ↦ by dsimp only; rw [pow_add]; exact hsub (g ^ m) (g ^ n)

/-- `spectralHomogenization σ g` agrees with `(subadditive_pow_comp hsub g).lim`. -/
theorem spectralHomogenization_eq_subadditive_lim {G : Type*} [Monoid G] {σ : G → ℝ}
    (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h) (g : G) :
    spectralHomogenization σ g = (subadditive_pow_comp hsub g).lim := by
  rw [spectralHomogenization_def, Subadditive.lim]
  congr 1; ext x; simp only [mem_range, mem_image, mem_Ici]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk⟩, fun ⟨n, hn, hx⟩ ↦ ⟨⟨n, hn⟩, hx⟩⟩

end SpectralHomogenizationMonoid

section SpectralHomogenizationGroup

variable {G : Type*} [Group G] {σ : G → ℝ}

/-- Every subadditive function $\sigma \colon G \to \mathbb{R}$ on a group satisfies
$0 \le \sigma(1)$. -/
theorem apply_one_nonneg_of_subadditive (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h) :
    0 ≤ σ 1 := by
  have h1 := hsub 1 1; rw [mul_one] at h1; linarith

/-- Two-sided sandwich $-\sigma(g^{-1}) \le \sigma(g^k) / k \le \sigma(g)$ for $k \in \mathbb{N}_+$.
-/
theorem neg_apply_inv_le_div_pow_and_le (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h)
    (g : G) (k : ℕ+) :
    -σ g⁻¹ ≤ σ (g ^ (k : ℕ)) / (k : ℝ) ∧ σ (g ^ (k : ℕ)) / (k : ℝ) ≤ σ g := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hpow (x : G) : σ (x ^ (k : ℕ)) ≤ (k : ℝ) * σ x := by
    have h := (subadditive_pow_comp hsub x).apply_mul_add_le ((k : ℕ) - 1) 1 1
    rw [mul_one, Nat.sub_add_cancel k.pos, pow_one, Nat.cast_sub k.pos, Nat.cast_one] at h
    linarith
  constructor
  · rw [le_div_iff₀ hk0]
    have h1 := hsub (g ^ (k : ℕ)) (g⁻¹ ^ (k : ℕ))
    rw [inv_pow, mul_inv_cancel, ← inv_pow] at h1
    linarith [apply_one_nonneg_of_subadditive hsub, hpow g⁻¹]
  · rw [div_le_iff₀ hk0]
    linarith [hpow g]

/-- Every normalized power quotient $\sigma(g^k) / k$ ($k \in \mathbb{N}_+$) upper-bounds
`spectralHomogenization σ g`. -/
theorem spectralHomogenization_le_div_pow (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h)
    (g : G) (k : ℕ+) : spectralHomogenization σ g ≤ σ (g ^ (k : ℕ)) / (k : ℝ) :=
  csInf_le ⟨-σ g⁻¹, by rintro _ ⟨m, rfl⟩; exact (neg_apply_inv_le_div_pow_and_le hsub g m).1⟩
    (mem_range_self k)

/-- **Fekete convergence on groups:** $\sigma(g^k) / k \to \mu_{\sigma}(g)$ as $k \to \infty$. -/
theorem tendsto_spectralHomogenization (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h) (g : G) :
    Tendsto (fun k : ℕ ↦ σ (g ^ k) / (k : ℝ)) atTop (𝓝 (spectralHomogenization σ g)) := by
  rw [spectralHomogenization_eq_subadditive_lim hsub g]
  refine (subadditive_pow_comp hsub g).tendsto_lim ⟨min 0 (-σ g⁻¹), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst hn; simp
  · exact (min_le_right _ _).trans
      (neg_apply_inv_le_div_pow_and_le hsub g ⟨n, Nat.pos_of_ne_zero hn⟩).1

/-- Two-sided interval bound $-\sigma(g^{-1}) \le \mu_{\sigma}(g) \le \sigma(g)$. -/
theorem neg_apply_inv_le_spectralHomogenization_and_le
    (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h) (g : G) :
    -σ g⁻¹ ≤ spectralHomogenization σ g ∧ spectralHomogenization σ g ≤ σ g :=
  ⟨le_csInf (range_nonempty _) fun _ ⟨k, hk⟩ ↦
      hk ▸ (neg_apply_inv_le_div_pow_and_le hsub g k).1,
   by simpa using spectralHomogenization_le_div_pow hsub g 1⟩

/-- Vanishing at the identity: $\mu_{\sigma}(1) = 0$. -/
theorem spectralHomogenization_one (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h) :
    spectralHomogenization σ 1 = 0 := by
  have htend := tendsto_spectralHomogenization hsub 1
  simp only [one_pow] at htend
  exact tendsto_nhds_unique htend (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Natural-power homogeneity $\mu_{\sigma}(g^m) = m\,\mu_{\sigma}(g)$ for all $m \in \mathbb{N}$.
-/
theorem spectralHomogenization_pow (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h)
    (g : G) (m : ℕ) :
    spectralHomogenization σ (g ^ m) = (m : ℝ) * spectralHomogenization σ g := by
  by_cases hm : m = 0
  · subst hm; simp [spectralHomogenization_one hsub]
  · have hm_real_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hscale : Tendsto (fun k : ℕ ↦ (m : ℝ) * (σ (g ^ (k * m)) / ((k * m : ℕ) : ℝ))) atTop
        (𝓝 ((m : ℝ) * spectralHomogenization σ g)) :=
      tendsto_const_nhds.mul <| (tendsto_spectralHomogenization hsub g).comp
        (Filter.tendsto_id.atTop_mul_const' (Nat.pos_of_ne_zero hm))
    refine tendsto_nhds_unique (tendsto_spectralHomogenization hsub (g ^ m)) (hscale.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with k _
    rw [pow_mul', Nat.cast_mul]; field_simp [hm_real_ne]

/-- Conjugation invariance $\mu_{\sigma}(h g h^{-1}) = \mu_{\sigma}(g)$ for all $g, h \in G$. -/
theorem spectralHomogenization_conj (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h) (g h : G) :
    spectralHomogenization σ (h * g * h⁻¹) = spectralHomogenization σ g := by
  have hle (x y : G) : spectralHomogenization σ (y * x * y⁻¹) ≤ spectralHomogenization σ x := by
    have hlim : Tendsto (fun k : ℕ ↦ (σ y + σ y⁻¹) / (k : ℝ) + σ (x ^ k) / (k : ℝ))
        atTop (𝓝 (0 + spectralHomogenization σ x)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_spectralHomogenization hsub x)
    rw [zero_add] at hlim
    refine le_of_tendsto_of_tendsto (tendsto_spectralHomogenization hsub (y * x * y⁻¹)) hlim ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [← add_div, conj_pow]
    exact div_le_div_of_nonneg_right (by linarith [hsub (y * x ^ k) y⁻¹, hsub y (x ^ k)])
      (Nat.cast_nonneg k)
  exact le_antisymm (hle g h) (by simpa [mul_assoc] using hle (h * g * h⁻¹) h⁻¹)

/-- Subadditivity on commuting elements: $g h = h g \implies \mu_{\sigma}(g h) \le \mu_{\sigma}(g) +
\mu_{\sigma}(h)$. -/
theorem _root_.Commute.spectralHomogenization_mul_le {g h : G} (hcomm : Commute g h)
    (hsub : ∀ x y : G, σ (x * y) ≤ σ x + σ y) :
    spectralHomogenization σ (g * h) ≤
      spectralHomogenization σ g + spectralHomogenization σ h := by
  refine le_of_tendsto_of_tendsto (tendsto_spectralHomogenization hsub (g * h))
    ((tendsto_spectralHomogenization hsub g).add (tendsto_spectralHomogenization hsub h)) ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  rw [← add_div, hcomm.mul_pow]
  exact div_le_div_of_nonneg_right (hsub (g ^ k) (h ^ k)) (Nat.cast_nonneg k)

end SpectralHomogenizationGroup

section QuasimorphismBoundedDefect

variable {G : Type*} [Group G] {σ : G → ℝ} {D : ℝ}

/-- Every uniform inversion-asymmetry bound $\sigma(g) + \sigma(g^{-1}) \le D$ satisfies $0 \le D$.
-/
theorem nonneg_of_add_inv_le (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h)
    (hbdd : ∀ g : G, σ g + σ g⁻¹ ≤ D) : 0 ≤ D := by
  have hb1 := hbdd 1; rw [inv_one] at hb1
  linarith [apply_one_nonneg_of_subadditive hsub]

/-- Bounded deviation $\mu_{\sigma}(g) \le \sigma(g) \le \mu_{\sigma}(g) + D$. -/
theorem spectralHomogenization_le_and_le_add (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h)
    (hbdd : ∀ g : G, σ g + σ g⁻¹ ≤ D) (g : G) :
    spectralHomogenization σ g ≤ σ g ∧ σ g ≤ spectralHomogenization σ g + D := by
  obtain ⟨hlow, hhigh⟩ := neg_apply_inv_le_spectralHomogenization_and_le hsub g
  exact ⟨hhigh, by linarith [hbdd g]⟩

/-- Inversion anti-symmetry $\mu_{\sigma}(g^{-1}) = -\mu_{\sigma}(g)$ under bounded asymmetry. -/
theorem spectralHomogenization_inv (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h)
    (hbdd : ∀ g : G, σ g + σ g⁻¹ ≤ D) (g : G) :
    spectralHomogenization σ g⁻¹ = -spectralHomogenization σ g := by
  have hnn : 0 ≤ spectralHomogenization σ g + spectralHomogenization σ g⁻¹ := by
    have hle := (Commute.refl g).inv_right.spectralHomogenization_mul_le hsub
    rwa [mul_inv_cancel, spectralHomogenization_one hsub] at hle
  have hnp : spectralHomogenization σ g + spectralHomogenization σ g⁻¹ ≤ 0 := by
    have hD0 : Tendsto (fun k : ℕ ↦ D / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine le_of_tendsto_of_tendsto
      ((tendsto_spectralHomogenization hsub g).add (tendsto_spectralHomogenization hsub g⁻¹))
      hD0 ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [← add_div, inv_pow]
    exact div_le_div_of_nonneg_right (hbdd (g ^ k)) (Nat.cast_nonneg k)
  linarith

/-- Integer-power homogeneity $\mu_{\sigma}(g^z) = z\,\mu_{\sigma}(g)$ for all $z \in \mathbb{Z}$.
-/
theorem spectralHomogenization_zpow (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h)
    (hbdd : ∀ g : G, σ g + σ g⁻¹ ≤ D) (g : G) (z : ℤ) :
    spectralHomogenization σ (g ^ z) = (z : ℝ) * spectralHomogenization σ g := by
  cases z with
  | ofNat m => simp [spectralHomogenization_pow hsub g m]
  | negSucc m =>
    rw [zpow_negSucc, spectralHomogenization_inv hsub hbdd,
      spectralHomogenization_pow hsub g (m + 1), Int.cast_negSucc]
    ring

/-- Additivity on commuting pairs: $g h = h g \implies \mu_{\sigma}(g h) = \mu_{\sigma}(g) +
\mu_{\sigma}(h)$. -/
theorem _root_.Commute.spectralHomogenization_mul {g h : G} (hcomm : Commute g h)
    (hsub : ∀ x y : G, σ (x * y) ≤ σ x + σ y) (hbdd : ∀ x : G, σ x + σ x⁻¹ ≤ D) :
    spectralHomogenization σ (g * h) =
      spectralHomogenization σ g + spectralHomogenization σ h := by
  refine le_antisymm (hcomm.spectralHomogenization_mul_le hsub) ?_
  have hle := ((hcomm.mul_left rfl).inv_right).spectralHomogenization_mul_le hsub
  rw [mul_inv_cancel_right, spectralHomogenization_inv hsub hbdd h] at hle
  linarith

/-- **Entov--Polterovich quasimorphism defect bound:**
$|\mu_{\sigma}(g h) - \mu_{\sigma}(g) - \mu_{\sigma}(h)| \le 2 D$. -/
theorem abs_spectralHomogenization_mul_sub_le (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h)
    (hbdd : ∀ g : G, σ g + σ g⁻¹ ≤ D) (g h : G) :
    |spectralHomogenization σ (g * h) - spectralHomogenization σ g -
        spectralHomogenization σ h| ≤ 2 * D := by
  have hup (x y : G) : spectralHomogenization σ (x * y) ≤
      spectralHomogenization σ x + spectralHomogenization σ y + 2 * D :=
    by linarith [(spectralHomogenization_le_and_le_add hsub hbdd (x * y)).1,
      (spectralHomogenization_le_and_le_add hsub hbdd x).2,
      (spectralHomogenization_le_and_le_add hsub hbdd y).2, hsub x y]
  have h2 := hup (g * h) h⁻¹
  rw [mul_inv_cancel_right, spectralHomogenization_inv hsub hbdd h] at h2
  exact abs_le.mpr ⟨by linarith, by linarith [hup g h]⟩

end QuasimorphismBoundedDefect

/-! ### Heavy and Superheavy Subsets and Partial Symplectic Quasi-States -/

section HeavySuperheavy

variable {X : Type*}

/-- A subset $Y \subseteq X$ is **$\zeta$-heavy** if $Y \neq \emptyset$ and $\inf_Y f \le \zeta(f)$
for every bounded function $f \colon X \to \mathbb{R}$. -/
def IsHeavy (ζ : (X → ℝ) → ℝ) (Y : Set X) : Prop :=
  Y.Nonempty ∧ ∀ f : X → ℝ, BddBelow (range f) → BddAbove (range f) → sInf (f '' Y) ≤ ζ f

/-- Definitional characterization of `IsHeavy`. -/
@[simp, grind =]
theorem isHeavy_iff {ζ : (X → ℝ) → ℝ} {Y : Set X} :
    IsHeavy ζ Y ↔
      Y.Nonempty ∧ ∀ f : X → ℝ, BddBelow (range f) → BddAbove (range f) → sInf (f '' Y) ≤ ζ f :=
  Iff.rfl

/-- A subset $Y \subseteq X$ is **$\zeta$-superheavy** if $Y \neq \emptyset$ and $\zeta(f) \le
\sup_Y f$ for every bounded function $f \colon X \to \mathbb{R}$. -/
def IsSuperheavy (ζ : (X → ℝ) → ℝ) (Y : Set X) : Prop :=
  Y.Nonempty ∧ ∀ f : X → ℝ, BddBelow (range f) → BddAbove (range f) → ζ f ≤ sSup (f '' Y)

/-- Definitional characterization of `IsSuperheavy`. -/
@[simp, grind =]
theorem isSuperheavy_iff {ζ : (X → ℝ) → ℝ} {Y : Set X} :
    IsSuperheavy ζ Y ↔
      Y.Nonempty ∧ ∀ f : X → ℝ, BddBelow (range f) → BddAbove (range f) → ζ f ≤ sSup (f '' Y) :=
  Iff.rfl

/-- Every $\zeta$-heavy subset is nonempty. -/
theorem IsHeavy.nonempty {ζ : (X → ℝ) → ℝ} {Y : Set X} (h : IsHeavy ζ Y) : Y.Nonempty := h.1

/-- Every $\zeta$-superheavy subset is nonempty. -/
theorem IsSuperheavy.nonempty {ζ : (X → ℝ) → ℝ} {Y : Set X} (h : IsSuperheavy ζ Y) :
    Y.Nonempty := h.1

/-- Duality between $\zeta$-heaviness and superheaviness for the dual functional
$f \mapsto -\zeta(-f)$. -/
theorem isHeavy_iff_isSuperheavy_neg {ζ : (X → ℝ) → ℝ} {Y : Set X} :
    IsHeavy ζ Y ↔ IsSuperheavy (fun f ↦ -ζ (-f)) Y := by
  refine and_congr_right fun _ ↦ ⟨fun h f hf_bb hf_ba ↦ ?_, fun h f hf_bb hf_ba ↦ ?_⟩
  · have hneg := h (-f) hf_ba.range_neg hf_bb.range_neg
    rw [show (-f) '' Y = Neg.neg '' (f '' Y) from image_comp Neg.neg f Y, image_neg_eq_neg,
      Real.sInf_neg] at hneg
    linarith
  · have hneg := h (-f) hf_ba.range_neg hf_bb.range_neg
    dsimp only at hneg
    rw [neg_neg, show (-f) '' Y = Neg.neg '' (f '' Y) from image_comp Neg.neg f Y,
      image_neg_eq_neg, Real.sSup_neg] at hneg
    linarith

/-- Upward monotonicity of $\zeta$-superheaviness under set inclusion. -/
theorem IsSuperheavy.mono {ζ : (X → ℝ) → ℝ} {Y₁ Y₂ : Set X} (h : IsSuperheavy ζ Y₁)
    (hsub : Y₁ ⊆ Y₂) : IsSuperheavy ζ Y₂ :=
  ⟨h.1.mono hsub, fun f hf_bb hf_ba ↦
    (h.2 f hf_bb hf_ba).trans
      (csSup_le_csSup (hf_ba.mono (image_subset_range f Y₂)) (h.1.image f) (image_mono hsub))⟩

/-- Upward monotonicity of $\zeta$-heaviness under set inclusion. -/
theorem IsHeavy.mono {ζ : (X → ℝ) → ℝ} {Y₁ Y₂ : Set X} (h : IsHeavy ζ Y₁) (hsub : Y₁ ⊆ Y₂) :
    IsHeavy ζ Y₂ :=
  isHeavy_iff_isSuperheavy_neg.mpr ((isHeavy_iff_isSuperheavy_neg.mp h).mono hsub)

private lemma apply_const_of_shift {ζ : (X → ℝ) → ℝ} (h0 : ζ 0 = 0)
    (hshift : ∀ (f : X → ℝ) (c : ℝ), BddBelow (range f) → BddAbove (range f) →
      ζ (fun x ↦ f x + c) = ζ f + c)
    (c : ℝ) : ζ (fun _ : X ↦ c) = c := by
  simpa [h0] using hshift 0 c finite_range_const.bddBelow finite_range_const.bddAbove

/-- On `[Nonempty X]`, `Set.univ` is both heavy and superheavy for any normalized monotone
shift-equivariant functional. -/
theorem isHeavy_univ_and_isSuperheavy_univ [Nonempty X] {ζ : (X → ℝ) → ℝ} (h0 : ζ 0 = 0)
    (hmono : ∀ {f g : X → ℝ}, BddBelow (range f) → BddAbove (range f) →
      BddBelow (range g) → BddAbove (range g) → (∀ x, f x ≤ g x) → ζ f ≤ ζ g)
    (hshift : ∀ (f : X → ℝ) (c : ℝ), BddBelow (range f) → BddAbove (range f) →
      ζ (fun x ↦ f x + c) = ζ f + c) :
    IsHeavy ζ univ ∧ IsSuperheavy ζ univ := by
  refine ⟨⟨univ_nonempty, fun f hf_bb hf_ba ↦ ?_⟩, ⟨univ_nonempty, fun f hf_bb hf_ba ↦ ?_⟩⟩
  · rw [image_univ, ← apply_const_of_shift h0 hshift (sInf (range f))]
    exact hmono finite_range_const.bddBelow finite_range_const.bddAbove hf_bb hf_ba fun x ↦
      csInf_le hf_bb (mem_range_self x)
  · rw [image_univ, ← apply_const_of_shift h0 hshift (sSup (range f))]
    exact hmono hf_bb hf_ba finite_range_const.bddBelow finite_range_const.bddAbove fun x ↦
      le_csSup hf_ba (mem_range_self x)

/-- **Vanishing characterization of $\zeta$-superheaviness** on nonnegative bounded functions
vanishing on $Y$. -/
theorem isSuperheavy_iff_eq_zero_of_nonneg {ζ : (X → ℝ) → ℝ} (h0 : ζ 0 = 0)
    (hmono : ∀ {f g : X → ℝ}, BddBelow (range f) → BddAbove (range f) →
      BddBelow (range g) → BddAbove (range g) → (∀ x, f x ≤ g x) → ζ f ≤ ζ g)
    (hshift : ∀ (f : X → ℝ) (c : ℝ), BddBelow (range f) → BddAbove (range f) →
      ζ (fun x ↦ f x + c) = ζ f + c) {Y : Set X} :
    IsSuperheavy ζ Y ↔
      Y.Nonempty ∧ ∀ g : X → ℝ, BddBelow (range g) → BddAbove (range g) →
        (∀ x, 0 ≤ g x) → (∀ y ∈ Y, g y = 0) → ζ g = 0 := by
  constructor
  · rintro ⟨hY, hsup⟩
    refine ⟨hY, fun g hg_bb hg_ba hnn hvan ↦ le_antisymm ?_ ?_⟩
    · have himg : g '' Y = {0} := Set.ext fun r ↦ ⟨fun ⟨y, hy, hr⟩ ↦ hr.symm.trans (hvan y hy),
        fun hr ↦ let ⟨y₀, hy₀⟩ := hY; ⟨y₀, hy₀, (hvan y₀ hy₀).trans hr.symm⟩⟩
      simpa [himg] using hsup g hg_bb hg_ba
    · simpa [show (fun _ : X ↦ (0 : ℝ)) = 0 from rfl, h0] using
        hmono finite_range_const.bddBelow finite_range_const.bddAbove hg_bb hg_ba hnn
  · rintro ⟨hY, hzero⟩
    refine ⟨hY, fun f hf_bb hf_ba ↦ ?_⟩
    set c := sSup (f '' Y)
    let g : X → ℝ := fun x ↦ max (f x - c) 0
    have hY_ba : BddAbove (f '' Y) := hf_ba.mono (image_subset_range f Y)
    obtain ⟨m, hm⟩ := hf_bb; obtain ⟨M, hM⟩ := hf_ba
    have hg_bb : BddBelow (range g) := ⟨0, by rintro _ ⟨x, rfl⟩; exact le_max_right _ _⟩
    have hg_ba : BddAbove (range g) := ⟨max (M - c) 0, by
      rintro _ ⟨x, rfl⟩; exact max_le_max (sub_le_sub_right (hM (mem_range_self x)) c) le_rfl⟩
    have hfc_bb : BddBelow (range fun x ↦ f x + -c) :=
      ⟨m - c, by rintro _ ⟨x, rfl⟩; linarith [hm (mem_range_self x)]⟩
    have hfc_ba : BddAbove (range fun x ↦ f x + -c) :=
      ⟨M - c, by rintro _ ⟨x, rfl⟩; linarith [hM (mem_range_self x)]⟩
    have hg0 : ζ g = 0 := hzero g hg_bb hg_ba (fun _ ↦ le_max_right _ _) fun y hy ↦
      max_eq_right (sub_nonpos.mpr (le_csSup hY_ba ⟨y, hy, rfl⟩))
    have hle := hmono hfc_bb hfc_ba hg_bb hg_ba fun x ↦ by
      simp only [g, sub_eq_add_neg]; exact le_max_left _ _
    rw [hshift f (-c) ⟨m, hm⟩ ⟨M, hM⟩, hg0] at hle; linarith

/-- **Vanishing characterization of $\zeta$-heaviness** on nonpositive bounded functions vanishing
on $Y$. -/
theorem isHeavy_iff_eq_zero_of_nonpos {ζ : (X → ℝ) → ℝ} (h0 : ζ 0 = 0)
    (hmono : ∀ {f g : X → ℝ}, BddBelow (range f) → BddAbove (range f) →
      BddBelow (range g) → BddAbove (range g) → (∀ x, f x ≤ g x) → ζ f ≤ ζ g)
    (hshift : ∀ (f : X → ℝ) (c : ℝ), BddBelow (range f) → BddAbove (range f) →
      ζ (fun x ↦ f x + c) = ζ f + c) {Y : Set X} :
    IsHeavy ζ Y ↔
      Y.Nonempty ∧ ∀ g : X → ℝ, BddBelow (range g) → BddAbove (range g) →
        (∀ x, g x ≤ 0) → (∀ y ∈ Y, g y = 0) → ζ g = 0 := by
  let ζ' : (X → ℝ) → ℝ := fun f ↦ -ζ (-f)
  have h0' : ζ' 0 = 0 := by simp [ζ', h0]
  have hmono' : ∀ {f g : X → ℝ}, BddBelow (range f) → BddAbove (range f) →
      BddBelow (range g) → BddAbove (range g) → (∀ x, f x ≤ g x) → ζ' f ≤ ζ' g :=
    fun hf_bb hf_ba hg_bb hg_ba hfg ↦ neg_le_neg <|
      hmono hg_ba.range_neg hg_bb.range_neg hf_ba.range_neg hf_bb.range_neg fun x ↦
        neg_le_neg (hfg x)
  have hshift' : ∀ (f : X → ℝ) (c : ℝ), BddBelow (range f) → BddAbove (range f) →
      ζ' (fun x ↦ f x + c) = ζ' f + c := fun f c hf_bb hf_ba ↦ by
    have hfn : -(fun x ↦ f x + c) = fun x ↦ (-f) x + -c := funext fun x ↦ neg_add (f x) c
    simp only [ζ', hfn, hshift (-f) (-c) hf_ba.range_neg hf_bb.range_neg]
    ring
  rw [isHeavy_iff_isSuperheavy_neg, isSuperheavy_iff_eq_zero_of_nonneg h0' hmono' hshift']
  refine and_congr_right fun _ ↦ ⟨fun h g hg_bb hg_ba hnp hvan ↦ ?_,
    fun h g hg_bb hg_ba hnn hvan ↦ ?_⟩
  · have hg := h (-g) hg_ba.range_neg hg_bb.range_neg
      (fun x ↦ neg_nonneg.mpr (hnp x)) (fun y hy ↦ by simp [hvan y hy])
    simp only [ζ', neg_neg, neg_eq_zero] at hg; exact hg
  · simp only [ζ', neg_eq_zero]
    exact h (-g) hg_ba.range_neg hg_bb.range_neg
      (fun x ↦ neg_nonpos.mpr (hnn x)) (fun y hy ↦ by simp [hvan y hy])

/-- Subadditivity $\zeta(f + (-f)) \le \zeta(f) + \zeta(-f)$ and $\zeta(0) = 0$ give
$0 \le \zeta(f) + \zeta(-f)$. -/
theorem zero_le_add_apply_neg_of_subadditive {ζ : (X → ℝ) → ℝ} (h0 : ζ 0 = 0)
    (hsub : ∀ f : X → ℝ, BddBelow (range f) → BddAbove (range f) → ζ (f + -f) ≤ ζ f + ζ (-f))
    {f : X → ℝ} (hf_bb : BddBelow (range f)) (hf_ba : BddAbove (range f)) :
    0 ≤ ζ f + ζ (-f) := by
  have h := hsub f hf_bb hf_ba; rwa [add_neg_cancel, h0] at h

/-- **Every $\zeta$-superheavy subset is $\zeta$-heavy** under opposite-sign subadditivity
$0 \le \zeta(f) + \zeta(-f)$. -/
theorem IsSuperheavy.isHeavy {ζ : (X → ℝ) → ℝ}
    (hsub_neg : ∀ f : X → ℝ, BddBelow (range f) → BddAbove (range f) → 0 ≤ ζ f + ζ (-f))
    {Y : Set X} (hY : IsSuperheavy ζ Y) : IsHeavy ζ Y := by
  refine ⟨hY.1, fun f hf_bb hf_ba ↦ ?_⟩
  have hneg := hY.2 (-f) hf_ba.range_neg hf_bb.range_neg
  rw [show (-f) '' Y = Neg.neg '' (f '' Y) from image_comp Neg.neg f Y, image_neg_eq_neg,
    Real.sSup_neg] at hneg
  linarith [hsub_neg f hf_bb hf_ba]

/-- Two-sided localization $\inf_Y f \le \zeta(f) \le \sup_Y f$ on any $\zeta$-superheavy subset. -/
theorem IsSuperheavy.sInf_le_and_le_sSup {ζ : (X → ℝ) → ℝ}
    (hsub_neg : ∀ f : X → ℝ, BddBelow (range f) → BddAbove (range f) → 0 ≤ ζ f + ζ (-f))
    {Y : Set X} (hY : IsSuperheavy ζ Y) {f : X → ℝ}
    (hf_bb : BddBelow (range f)) (hf_ba : BddAbove (range f)) :
    sInf (f '' Y) ≤ ζ f ∧ ζ f ≤ sSup (f '' Y) :=
  ⟨(hY.isHeavy hsub_neg).2 f hf_bb hf_ba, hY.2 f hf_bb hf_ba⟩

/-- **Entov--Polterovich heavy--superheavy intersection theorem:** every $\zeta$-superheavy subset
$Y_1 \subseteq X$ intersects every $\zeta$-heavy subset $Y_2 \subseteq X$. -/
theorem IsSuperheavy.inter_nonempty_of_isHeavy {ζ : (X → ℝ) → ℝ} {Y₁ Y₂ : Set X}
    (h₁ : IsSuperheavy ζ Y₁) (h₂ : IsHeavy ζ Y₂) : (Y₁ ∩ Y₂).Nonempty := by
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let f : X → ℝ := fun x ↦ if x ∈ Y₂ then 1 else 0
  have hf_bb : BddBelow (range f) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; simp only [f]; split_ifs <;> norm_num⟩
  have hf_ba : BddAbove (range f) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; simp only [f]; split_ifs <;> norm_num⟩
  have himg₁ : f '' Y₁ = {0} := Set.ext fun r ↦
    ⟨fun ⟨y, hy, hr⟩ ↦ by
      have hy2 : y ∉ Y₂ := fun hy2 ↦ Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hy, hy2⟩
      simpa [f, hy2] using hr.symm,
     fun hr ↦ let ⟨y₁, hy₁⟩ := h₁.1
      have hy2 : y₁ ∉ Y₂ := fun hy2 ↦ Set.eq_empty_iff_forall_notMem.mp hemp y₁ ⟨hy₁, hy2⟩
      ⟨y₁, hy₁, by simp [f, hy2, mem_singleton_iff.mp hr]⟩⟩
  have himg₂ : f '' Y₂ = {1} := Set.ext fun r ↦
    ⟨fun ⟨y, hy, hr⟩ ↦ by simpa [f, hy] using hr.symm,
     fun hr ↦ let ⟨y₂, hy₂⟩ := h₂.1
      ⟨y₂, hy₂, by simp [f, hy₂, mem_singleton_iff.mp hr]⟩⟩
  have hle₁ := h₁.2 f hf_bb hf_ba
  have hle₂ := h₂.2 f hf_bb hf_ba
  rw [himg₁, csSup_singleton] at hle₁; rw [himg₂, csInf_singleton] at hle₂
  linarith

/-- Any two $\zeta$-superheavy subsets intersect under opposite-sign subadditivity. -/
theorem IsSuperheavy.inter_nonempty {ζ : (X → ℝ) → ℝ}
    (hsub_neg : ∀ f : X → ℝ, BddBelow (range f) → BddAbove (range f) → 0 ≤ ζ f + ζ (-f))
    {Y₁ Y₂ : Set X} (h₁ : IsSuperheavy ζ Y₁) (h₂ : IsSuperheavy ζ Y₂) : (Y₁ ∩ Y₂).Nonempty :=
  h₁.inter_nonempty_of_isHeavy (h₂.isHeavy hsub_neg)

end HeavySuperheavy

section FloerWitnesses

/-- Non-additive subadditive functional $\sigma(g) = \mathrm{toAdd}(g) + 1$ on `Multiplicative ℤ`
with bounded inversion asymmetry $\sigma(g) + \sigma(g^{-1}) = 2$. -/
def shiftedIntSubadditive (g : Multiplicative ℤ) : ℝ :=
  ((Multiplicative.toAdd g : ℤ) : ℝ) + 1

/-- On `Multiplicative ℤ`, `shiftedIntSubadditive` is strictly non-additive ($\sigma(1) = 1$) yet
subadditive with asymmetry $D = 2$, and `spectralHomogenization` recovers `toAdd`. -/
theorem spectralHomogenization_shiftedIntSubadditive (g : Multiplicative ℤ) :
    shiftedIntSubadditive 1 = 1 ∧
      (∀ x y, shiftedIntSubadditive (x * y) ≤
        shiftedIntSubadditive x + shiftedIntSubadditive y) ∧
      (∀ x, shiftedIntSubadditive x + shiftedIntSubadditive x⁻¹ ≤ 2) ∧
      spectralHomogenization shiftedIntSubadditive g = ((Multiplicative.toAdd g : ℤ) : ℝ) := by
  have hsub (x y : Multiplicative ℤ) :
      shiftedIntSubadditive (x * y) ≤ shiftedIntSubadditive x + shiftedIntSubadditive y := by
    simp only [shiftedIntSubadditive, toAdd_mul, Int.cast_add]; linarith
  have hbdd (x : Multiplicative ℤ) :
      shiftedIntSubadditive x + shiftedIntSubadditive x⁻¹ ≤ 2 := by
    simp only [shiftedIntSubadditive, toAdd_inv, Int.cast_neg]; linarith
  refine ⟨by simp [shiftedIntSubadditive], hsub, hbdd, ?_⟩
  set a : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ)
  have h0 : Tendsto (fun k : ℕ ↦ a + 1 / (k : ℝ)) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h0
  refine tendsto_nhds_unique (tendsto_spectralHomogenization hsub g) (h0.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [shiftedIntSubadditive, toAdd_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, a]
  field_simp [hk_ne]

/-- Subadditive partial quasi-state $\zeta_{\max}(f) = \max(f(0), f(1))$ on `Fin 2`. -/
def finTwoMaxQuasiState (f : Fin 2 → ℝ) : ℝ := max (f 0) (f 1)

/-- Evaluation of `finTwoMaxQuasiState` on $f \colon \mathrm{Fin}\,2 \to \mathbb{R}$. -/
@[simp, grind =]
theorem finTwoMaxQuasiState_apply (f : Fin 2 → ℝ) :
    finTwoMaxQuasiState f = max (f 0) (f 1) := by rfl

/-- On `Fin 2`, `{0}` is `finTwoMaxQuasiState`-heavy but **not** superheavy (showing the converse of
`IsSuperheavy.isHeavy` fails), while `{0}` is superheavy and `{1}` is not heavy for `f ↦ f 0`. -/
theorem finTwo_heavy_superheavy_witnesses :
    IsHeavy finTwoMaxQuasiState ({0} : Set (Fin 2)) ∧
      ¬ IsSuperheavy finTwoMaxQuasiState ({0} : Set (Fin 2)) ∧
      IsSuperheavy (fun f : Fin 2 → ℝ ↦ f 0) ({0} : Set (Fin 2)) ∧
      ¬ IsHeavy (fun f : Fin 2 → ℝ ↦ f 0) ({1} : Set (Fin 2)) := by
  refine ⟨⟨⟨0, mem_singleton 0⟩, fun f _ _ ↦ ?_⟩, fun hsup ↦ ?_,
    ⟨⟨0, mem_singleton 0⟩, fun f _ _ ↦ by rw [image_singleton, csSup_singleton]⟩, fun hheavy ↦ ?_⟩
  · rw [image_singleton, csInf_singleton, finTwoMaxQuasiState_apply]; exact le_max_left _ _
  · let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    have hle := hsup.2 f (Set.toFinite _).bddBelow (Set.toFinite _).bddAbove
    rw [image_singleton, csSup_singleton, finTwoMaxQuasiState_apply] at hle
    norm_num [f] at hle
  · let f : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have hle := hheavy.2 f (Set.toFinite _).bddBelow (Set.toFinite _).bddAbove
    rw [image_singleton, csInf_singleton] at hle
    norm_num [f] at hle

end FloerWitnesses

end TauCeti.Floer
