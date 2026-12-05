module

public import PaperLib.RepresentationTheory.Tensor.External
public import TauCeti.NumberTheory.LocalField.Herbrand.ArtinConductor
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Character.Twist

import TauCeti.LinearAlgebra.Exact
import TauCeti.RepresentationTheory.Dual

/-!
# Higher-Rank Artin and Swan Conductors and the Hasse–Arf Bridge

Higher-rank Artin and Swan conductors (`artinConductorNum`, `swanConductorNum`,
`artinConductorRat`, `swanConductorRat`) for finite-dimensional `E`-representations relative to
ramification filtrations `G_fil : ℕ → Subgroup G`: finite truncation, tame-wild decomposition,
unramified/tame vanishing equivalences, isomorphism and unconditional field-extension invariance,
direct-sum and Reynolds short-exact-sequence additivity, contragredient duality, character twists,
and the local-field Hasse–Arf rank-one integrality bridge to `TauCeti.LocalFieldsRamification`.

## Main declarations

* `Representation.IsRamificationFiltration`, `Representation.invariantCodim`,
  `Representation.tameDefect`, `Representation.artinConductorNum`,
  `Representation.swanConductorNum`, `Representation.artinConductorRat`,
  `Representation.swanConductorRat`: filtrations, codimensions, and Artin and Swan conductors.
* `Representation.artinConductorRat_eq_tameDefect_add_swanConductorRat`,
  `Representation.artinConductorRat_eq_zero_iff`, `Representation.swanConductorRat_eq_zero_iff`:
  tame-wild decomposition and sharp unramified and tame vanishing equivalences.
* `Representation.finrank_invariants_comp_baseChange`, `Representation.artinConductorRat_prod`,
  `Representation.artinConductorRat_eq_add_of_shortExact`, `Representation.artinConductorRat_dual`,
  `Representation.swanConductorRat_charTwist_of_le_ker`: base-change, exactness, dual, and twists.
* `Representation.localLowerFiltration`, `Representation.localArtinConductorRat`,
  `Representation.localSwanConductorRat`, `Representation.localArtinConductorRat_ofLinearCharacter`,
  `Representation.exists_nat_eq_localSwanConductorRat_ofLinearCharacter`: Hasse–Arf bridge.
-/

public section

open scoped TensorProduct

namespace Representation

/-! ### Ramification filtrations, invariant codimensions, and Artin and Swan conductors -/

section Filtration

variable {G : Type*} [Group G]

/-- An indexed sequence of subgroups `G_fil : ℕ → Subgroup G` is a *ramification filtration* on `G`
if it is antitone (`i ≤ j → G_fil j ≤ G_fil i`) and eventually trivial (`∃ N : ℕ, G_fil N = ⊥`). -/
def IsRamificationFiltration (G_fil : ℕ → Subgroup G) : Prop :=
  Antitone G_fil ∧ ∃ N : ℕ, G_fil N = ⊥

/-- Definitional equality expanding `IsRamificationFiltration G_fil`. -/
theorem isRamificationFiltration_def (G_fil : ℕ → Subgroup G) :
    IsRamificationFiltration G_fil = (Antitone G_fil ∧ ∃ N : ℕ, G_fil N = ⊥) := (rfl)

/-- `G_fil` is a ramification filtration iff it is antitone and eventually reaches `⊥`. -/
@[simp, grind =] theorem isRamificationFiltration_iff {G_fil : ℕ → Subgroup G} :
    IsRamificationFiltration G_fil ↔ Antitone G_fil ∧ ∃ N : ℕ, G_fil N = ⊥ := Iff.rfl

/-- A ramification filtration is antitone. -/
theorem IsRamificationFiltration.antitone {G_fil : ℕ → Subgroup G}
    (h : IsRamificationFiltration G_fil) : Antitone G_fil := h.1

/-- A ramification filtration reaches the trivial subgroup at some natural index `N`. -/
theorem IsRamificationFiltration.exists_eq_bot {G_fil : ℕ → Subgroup G}
    (h : IsRamificationFiltration G_fil) : ∃ N : ℕ, G_fil N = ⊥ := h.2

/-- If a ramification filtration is trivial at `N`, it remains trivial at every `i ≥ N`. -/
theorem IsRamificationFiltration.eq_bot_of_le {G_fil : ℕ → Subgroup G}
    (h : IsRamificationFiltration G_fil) {N i : ℕ} (hN : G_fil N = ⊥) (hi : N ≤ i) :
    G_fil i = ⊥ := eq_bot_iff.mpr ((h.antitone hi).trans (eq_bot_iff.mp hN))

/-- Shifting a ramification filtration by one step preserves `IsRamificationFiltration`. -/
theorem IsRamificationFiltration.shift_one {G_fil : ℕ → Subgroup G}
    (h : IsRamificationFiltration G_fil) : IsRamificationFiltration (fun j ↦ G_fil (j + 1)) :=
  let ⟨N, hN⟩ := h.exists_eq_bot
  ⟨fun _ _ hij ↦ h.antitone (Nat.add_le_add_right hij 1), N, h.eq_bot_of_le hN (Nat.le_succ N)⟩

/-- Every subgroup of a finite group has strictly positive `Nat.card`. -/
theorem natCard_subgroup_pos [Finite G] (H : Subgroup G) : 0 < Nat.card H := Nat.card_pos

end Filtration
section ConductorsDef

variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]

/-- For any subgroup `H ≤ G` and finite-dimensional `E`-representation `ρ` on `V`, the subspace of
`H`-invariants has dimension at most `Module.finrank E V`. -/
theorem finrank_invariants_le [FiniteDimensional E V] (H : Subgroup G) (ρ : Representation E G V) :
    Module.finrank E (invariants (ρ.comp H.subtype)) ≤ Module.finrank E V := Submodule.finrank_le _

/-- The `H`-invariant codimension `dim_E V - dim_E V^H` of an `E`-representation `ρ` of `G`. -/
noncomputable def invariantCodim (H : Subgroup G) (ρ : Representation E G V) : ℕ :=
  Module.finrank E V - Module.finrank E (invariants (ρ.comp H.subtype))

/-- Definitional expansion of `invariantCodim H ρ` as `finrank E V - finrank E V^H`. -/
theorem invariantCodim_def (H : Subgroup G) (ρ : Representation E G V) :
    invariantCodim H ρ =
      Module.finrank E V - Module.finrank E (invariants (ρ.comp H.subtype)) := (rfl)

/-- For finite-dimensional `V`, `invariantCodim H ρ + finrank E V^H = finrank E V`. -/
@[simp, grind =] theorem invariantCodim_add_finrank_invariants [FiniteDimensional E V]
    (H : Subgroup G) (ρ : Representation E G V) :
    invariantCodim H ρ + Module.finrank E (invariants (ρ.comp H.subtype)) = Module.finrank E V :=
  Nat.sub_add_cancel (finrank_invariants_le H ρ)

/-- The tame ramification defect `ε(G₀, ρ) := dim_E V - dim_E V^{G₀}` of `ρ` at `G₀ ≤ G`. -/
noncomputable def tameDefect (G₀ : Subgroup G) (ρ : Representation E G V) : ℕ := invariantCodim G₀ ρ

/-- Definitional identification of `tameDefect G₀ ρ` with `invariantCodim G₀ ρ`. -/
theorem tameDefect_def (G₀ : Subgroup G) (ρ : Representation E G V) :
    tameDefect G₀ ρ = invariantCodim G₀ ρ := (rfl)

/-- The scaled Artin conductor `N_Art(G_•, ρ) = ∑ᶠ i, |G_i| * codim_E(V^{G_i}) ∈ ℕ`. -/
noncomputable def artinConductorNum (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) : ℕ :=
  ∑ᶠ i : ℕ, Nat.card (G_fil i) * invariantCodim (G_fil i) ρ

/-- Definitional expansion of `artinConductorNum G_fil ρ` as a `finsum` over `ℕ`. -/
theorem artinConductorNum_def (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    artinConductorNum G_fil ρ = ∑ᶠ i : ℕ, Nat.card (G_fil i) * invariantCodim (G_fil i) ρ := (rfl)

/-- The scaled Swan conductor `N_Sw(G_•, ρ) = ∑ᶠ j, |G_{j + 1}| * codim_E(V^{G_{j + 1}}) ∈ ℕ`. -/
noncomputable def swanConductorNum (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) : ℕ :=
  ∑ᶠ j : ℕ, Nat.card (G_fil (j + 1)) * invariantCodim (G_fil (j + 1)) ρ

/-- Definitional expansion of `swanConductorNum G_fil ρ` as a shifted `finsum` over `ℕ`. -/
theorem swanConductorNum_def (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    swanConductorNum G_fil ρ =
      ∑ᶠ j : ℕ, Nat.card (G_fil (j + 1)) * invariantCodim (G_fil (j + 1)) ρ := (rfl)

/-- The rational Artin conductor `f_ℚ(G_•, ρ) = N_Art(G_•, ρ) / |G_0| ∈ ℚ` for `[Finite G]`. -/
noncomputable def artinConductorRat [Finite G] (G_fil : ℕ → Subgroup G)
    (ρ : Representation E G V) : ℚ :=
  let _ : Fintype (G_fil 0) := Fintype.ofFinite (G_fil 0)
  (artinConductorNum G_fil ρ : ℚ) / (Fintype.card (G_fil 0) : ℚ)

/-- Expresses `artinConductorRat G_fil ρ` as `artinConductorNum G_fil ρ / Nat.card (G_fil 0)`. -/
theorem artinConductorRat_def [Finite G] (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    artinConductorRat G_fil ρ = (artinConductorNum G_fil ρ : ℚ) / (Nat.card (G_fil 0) : ℚ) := by
  let _ : Fintype (G_fil 0) := Fintype.ofFinite (G_fil 0)
  rw [artinConductorRat, Nat.card_eq_fintype_card]

/-- Clearing the denominator `Nat.card (G_fil 0)` from `artinConductorRat G_fil ρ` recovers
`(artinConductorNum G_fil ρ : ℚ)`. -/
@[simp, grind =] theorem artinConductorRat_mul_card [Finite G] (G_fil : ℕ → Subgroup G)
    (ρ : Representation E G V) :
    artinConductorRat G_fil ρ * (Nat.card (G_fil 0) : ℚ) = (artinConductorNum G_fil ρ : ℚ) := by
  rw [artinConductorRat_def]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne')

/-- The rational Swan conductor `sw_ℚ(G_•, ρ) = N_Sw(G_•, ρ) / |G_0| ∈ ℚ` for `[Finite G]`. -/
noncomputable def swanConductorRat [Finite G] (G_fil : ℕ → Subgroup G)
    (ρ : Representation E G V) : ℚ :=
  let _ : Fintype (G_fil 0) := Fintype.ofFinite (G_fil 0)
  (swanConductorNum G_fil ρ : ℚ) / (Fintype.card (G_fil 0) : ℚ)

/-- Expresses `swanConductorRat G_fil ρ` as `swanConductorNum G_fil ρ / Nat.card (G_fil 0)`. -/
theorem swanConductorRat_def [Finite G] (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    swanConductorRat G_fil ρ = (swanConductorNum G_fil ρ : ℚ) / (Nat.card (G_fil 0) : ℚ) := by
  let _ : Fintype (G_fil 0) := Fintype.ofFinite (G_fil 0)
  rw [swanConductorRat, Nat.card_eq_fintype_card]

/-- Clearing the denominator `Nat.card (G_fil 0)` from `swanConductorRat G_fil ρ` recovers
`(swanConductorNum G_fil ρ : ℚ)`. -/
@[simp, grind =] theorem swanConductorRat_mul_card [Finite G] (G_fil : ℕ → Subgroup G)
    (ρ : Representation E G V) :
    swanConductorRat G_fil ρ * (Nat.card (G_fil 0) : ℚ) = (swanConductorNum G_fil ρ : ℚ) := by
  rw [swanConductorRat_def]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne')

end ConductorsDef

/-! ### Finite truncation, tame-wild decomposition, and vanishing criteria -/

section VanishingAndTruncation

variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]
/-- The rational Swan conductor is nonnegative. -/
theorem swanConductorRat_nonneg [Finite G] (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    0 ≤ swanConductorRat G_fil ρ := by rw [swanConductorRat_def]; positivity

/-- The rational Artin conductor vanishes iff the scaled Artin conductor vanishes. -/
@[simp, grind =] theorem artinConductorRat_eq_zero_iff_num [Finite G] (G_fil : ℕ → Subgroup G)
    (ρ : Representation E G V) : artinConductorRat G_fil ρ = 0 ↔ artinConductorNum G_fil ρ = 0 := by
  rw [artinConductorRat_def, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne'), Nat.cast_eq_zero]

/-- The rational Swan conductor vanishes iff the scaled Swan conductor vanishes. -/
@[simp, grind =] theorem swanConductorRat_eq_zero_iff_num [Finite G] (G_fil : ℕ → Subgroup G)
    (ρ : Representation E G V) : swanConductorRat G_fil ρ = 0 ↔ swanConductorNum G_fil ρ = 0 := by
  rw [swanConductorRat_def, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne'), Nat.cast_eq_zero]

variable [FiniteDimensional E V]

/-- Unramified codimension vanishing: `invariantCodim H ρ = 0` if and only if `H ≤ ρ.ker`. -/
@[simp, grind =] theorem invariantCodim_eq_zero_iff (H : Subgroup G) (ρ : Representation E G V) :
    invariantCodim H ρ = 0 ↔ H ≤ ρ.ker := by
  have htop : invariants (ρ.comp H.subtype) = ⊤ ↔ H ≤ ρ.ker := by
    rw [Submodule.eq_top_iff']
    refine ⟨fun h g hg ↦ LinearMap.ext fun v ↦ h v ⟨g, hg⟩, fun h v ⟨g, hg⟩ ↦ ?_⟩
    have hg1 : ρ g = 1 := h hg; simp [hg1]
  rw [invariantCodim_def, Nat.sub_eq_zero_iff_le, ← htop]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (le_antisymm (finrank_invariants_le H ρ) h),
    fun h ↦ by rw [h, finrank_top]⟩

/-- The tame ramification defect at `G₀` vanishes if and only if `G₀ ≤ ρ.ker`. -/
@[simp, grind =] theorem tameDefect_eq_zero_iff (G₀ : Subgroup G) (ρ : Representation E G V) :
    tameDefect G₀ ρ = 0 ↔ G₀ ≤ ρ.ker := invariantCodim_eq_zero_iff G₀ ρ

/-- At the trivial subgroup `⊥`, the invariant codimension vanishes identically. -/
@[simp, grind =] theorem invariantCodim_bot (ρ : Representation E G V) :
    invariantCodim (⊥ : Subgroup G) ρ = 0 := (invariantCodim_eq_zero_iff ⊥ ρ).mpr bot_le

/-- The invariant codimension of the trivial representation vanishes for every subgroup `H`. -/
@[simp, grind =] theorem invariantCodim_trivial (H : Subgroup G) :
    invariantCodim H (Representation.trivial E G V) = 0 :=
  (invariantCodim_eq_zero_iff H _).mpr fun _ _ ↦ rfl

/-- Finite truncation of the scaled Artin conductor at any index `N` with `G_fil N = ⊥`. -/
theorem artinConductorNum_eq_sum_range {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) {N : ℕ} (hN : G_fil N = ⊥) (ρ : Representation E G V) :
    artinConductorNum G_fil ρ =
      ∑ i ∈ Finset.range N, Nat.card (G_fil i) * invariantCodim (G_fil i) ρ := by
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  rw [Function.mem_support, ne_eq] at hi
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hle
  exact hi (by rw [hG.eq_bot_of_le hN (not_lt.mp hle), invariantCodim_bot, mul_zero])

/-- Finite truncation of the scaled Swan conductor at any index `N` with `G_fil N = ⊥`. -/
theorem swanConductorNum_eq_sum_range {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) {N : ℕ} (hN : G_fil N = ⊥) (ρ : Representation E G V) :
    swanConductorNum G_fil ρ =
      ∑ j ∈ Finset.range N, Nat.card (G_fil (j + 1)) * invariantCodim (G_fil (j + 1)) ρ :=
  artinConductorNum_eq_sum_range hG.shift_one (hG.eq_bot_of_le hN (Nat.le_succ N)) ρ

/-- Tame-wild decomposition of the scaled Artin conductor:
`N_Art(G_•, ρ) = |G_0| * ε(G_0, ρ) + N_Sw(G_•, ρ)`. -/
theorem artinConductorNum_eq_add_swanConductorNum {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    artinConductorNum G_fil ρ =
      Nat.card (G_fil 0) * tameDefect (G_fil 0) ρ + swanConductorNum G_fil ρ := by
  obtain ⟨N, hN⟩ := hG.exists_eq_bot
  rw [artinConductorNum_eq_sum_range hG (hG.eq_bot_of_le hN (Nat.le_succ N)) ρ,
    swanConductorNum_eq_sum_range hG hN ρ, Finset.sum_range_succ', add_comm, tameDefect_def]

/-- Tame-wild decomposition of the rational Artin conductor:
`f_ℚ(G_•, ρ) = ε(G_0, ρ) + sw_ℚ(G_•, ρ)`. -/
theorem artinConductorRat_eq_tameDefect_add_swanConductorRat [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    artinConductorRat G_fil ρ = (tameDefect (G_fil 0) ρ : ℚ) + swanConductorRat G_fil ρ := by
  have hpos : (Nat.card (G_fil 0) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne'
  rw [artinConductorRat_def, swanConductorRat_def, artinConductorNum_eq_add_swanConductorNum hG ρ,
    Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_left₀ _ hpos]

/-- Under a ramification filtration on a finite group, `sw_ℚ(G_•, ρ) ≤ f_ℚ(G_•, ρ)`. -/
theorem swanConductorRat_le_artinConductorRat [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    swanConductorRat G_fil ρ ≤ artinConductorRat G_fil ρ := by
  rw [artinConductorRat_eq_tameDefect_add_swanConductorRat hG ρ]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Sharp vanishing criterion for the scaled Artin conductor:
`N_Art(G_•, ρ) = 0` if and only if `G_0 ≤ ker(ρ)`. -/
theorem artinConductorNum_eq_zero_iff [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    artinConductorNum G_fil ρ = 0 ↔ G_fil 0 ≤ ρ.ker := by
  obtain ⟨N, hN⟩ := hG.exists_eq_bot
  rw [artinConductorNum_eq_sum_range hG hN ρ, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h0 i _ ↦ ?_⟩
  · cases N with
    | zero => rw [hN]; exact bot_le
    | succ m =>
      rcases mul_eq_zero.mp (h 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))) with hcard | hcodim
      · exact False.elim ((natCard_subgroup_pos (G_fil 0)).ne' hcard)
      · exact (invariantCodim_eq_zero_iff (G_fil 0) ρ).mp hcodim
  · rw [(invariantCodim_eq_zero_iff (G_fil i) ρ).mpr ((hG.antitone (Nat.zero_le i)).trans h0),
      mul_zero]

/-- Sharp vanishing criterion for the rational Artin conductor:
`f_ℚ(G_•, ρ) = 0` if and only if `G_0 ≤ ker(ρ)`. -/
theorem artinConductorRat_eq_zero_iff [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    artinConductorRat G_fil ρ = 0 ↔ G_fil 0 ≤ ρ.ker :=
  (artinConductorRat_eq_zero_iff_num G_fil ρ).trans (artinConductorNum_eq_zero_iff hG ρ)

/-- Sharp vanishing criterion for the scaled Swan conductor:
`N_Sw(G_•, ρ) = 0` if and only if `G_1 ≤ ker(ρ)`. -/
theorem swanConductorNum_eq_zero_iff [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    swanConductorNum G_fil ρ = 0 ↔ G_fil 1 ≤ ρ.ker := artinConductorNum_eq_zero_iff hG.shift_one ρ

/-- Sharp vanishing criterion for the rational Swan conductor:
`sw_ℚ(G_•, ρ) = 0` if and only if `G_1 ≤ ker(ρ)`. -/
theorem swanConductorRat_eq_zero_iff [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    swanConductorRat G_fil ρ = 0 ↔ G_fil 1 ≤ ρ.ker :=
  (swanConductorRat_eq_zero_iff_num G_fil ρ).trans (swanConductorNum_eq_zero_iff hG ρ)

/-- For a tamely ramified representation (`G_1 ≤ ker(ρ)`), `artinConductorRat` equals the
natural-number tame defect `(tameDefect (G_fil 0) ρ : ℚ)`. -/
theorem artinConductorRat_eq_tameDefect_of_le_ker [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) {ρ : Representation E G V} (htame : G_fil 1 ≤ ρ.ker) :
    artinConductorRat G_fil ρ = (tameDefect (G_fil 0) ρ : ℚ) := by
  rw [artinConductorRat_eq_tameDefect_add_swanConductorRat hG ρ,
    (swanConductorRat_eq_zero_iff hG ρ).mpr htame, add_zero]

end VanishingAndTruncation

/-! ### Equivariant isomorphism and unconditional field-extension invariance -/
section EquivInvariance

variable {E G V₁ V₂ : Type*} [Field E] [Group G] [AddCommGroup V₁] [Module E V₁]
  [AddCommGroup V₂] [Module E V₂] {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂}

/-- An equivariant isomorphism preserves `invariantCodim` at every subgroup `H`. -/
theorem Equiv.invariantCodim_eq (e : ρ₁.Equiv ρ₂) (H : Subgroup G) :
    invariantCodim H ρ₁ = invariantCodim H ρ₂ := by
  rw [invariantCodim_def, invariantCodim_def, e.toLinearEquiv.finrank_eq,
    (e.res H.subtype).invariantsLinearEquiv.finrank_eq]

/-- An equivariant isomorphism preserves the scaled Artin conductor `artinConductorNum`. -/
theorem Equiv.artinConductorNum_eq (e : ρ₁.Equiv ρ₂) (G_fil : ℕ → Subgroup G) :
    artinConductorNum G_fil ρ₁ = artinConductorNum G_fil ρ₂ := by
  simp_rw [artinConductorNum_def, e.invariantCodim_eq]

/-- An equivariant isomorphism preserves the scaled Swan conductor `swanConductorNum`. -/
theorem Equiv.swanConductorNum_eq (e : ρ₁.Equiv ρ₂) (G_fil : ℕ → Subgroup G) :
    swanConductorNum G_fil ρ₁ = swanConductorNum G_fil ρ₂ := by
  simp_rw [swanConductorNum_def, e.invariantCodim_eq]

/-- An equivariant isomorphism preserves the rational Artin conductor `artinConductorRat`. -/
theorem Equiv.artinConductorRat_eq [Finite G] (e : ρ₁.Equiv ρ₂) (G_fil : ℕ → Subgroup G) :
    artinConductorRat G_fil ρ₁ = artinConductorRat G_fil ρ₂ := by
  rw [artinConductorRat_def, artinConductorRat_def, e.artinConductorNum_eq]

/-- An equivariant isomorphism preserves the rational Swan conductor `swanConductorRat`. -/
theorem Equiv.swanConductorRat_eq [Finite G] (e : ρ₁.Equiv ρ₂) (G_fil : ℕ → Subgroup G) :
    swanConductorRat G_fil ρ₁ = swanConductorRat G_fil ρ₂ := by
  rw [swanConductorRat_def, swanConductorRat_def, e.swanConductorNum_eq]

end EquivInvariance
section BaseChangeInvariance

variable (F : Type*) {E G V : Type*} [Field E] [Field F] [Algebra E F] [Group G]
  [AddCommGroup V] [Module E V]

/-- Unconditional dimension invariance of `G`-invariants under arbitrary field extensions `F / E`
in all characteristics (requiring neither `[Finite G]` nor separability of `F / E`), proved via an
`E`-basis of `F` identifying `(F ⊗[E] V)^G` with `F ⊗[E] V^G`. -/
theorem finrank_invariants_baseChange (ρ : Representation E G V) :
    Module.finrank F (ρ.baseChange F).invariants = Module.finrank E ρ.invariants := by
  classical
  let b := Module.Free.chooseBasis E F
  let eV := TensorProduct.equivFinsuppOfBasisLeft b (N := V)
  let eInv := TensorProduct.equivFinsuppOfBasisLeft b (N := ρ.invariants)
  let toInv : F ⊗[E] ρ.invariants →ₗ[F] (ρ.baseChange F).invariants :=
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : F →ₗ[F] F)
      ρ.invariants.subtype).codRestrict (ρ.baseChange F).invariants fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a v =>
          rw [Representation.mem_invariants]
          exact fun g ↦ by simpa using congrArg (a ⊗ₜ[E] ·) (v.2 g)
        | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hcomm (u : F ⊗[E] ρ.invariants) (i) : eV (toInv u).1 i = (eInv u i : V) := by
    induction u using TensorProduct.inductionOn with
    | tmul a v => simp [toInv, eV, eInv]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, Submodule.coe_add, Finsupp.add_apply, hu₁, hu₂]
  have hbij : Function.Bijective toInv := by
    refine ⟨fun x y hxy ↦ eInv.injective <| Finsupp.ext fun i ↦ Subtype.ext ?_, fun z ↦ ?_⟩
    · have h1 := congrArg (fun w : (ρ.baseChange F).invariants ↦ eV w.1 i) hxy
      rwa [hcomm, hcomm] at h1
    · have hz (i) : eV z.1 i ∈ ρ.invariants := fun g ↦ by
        have hg := congrArg (fun w ↦ eV w i) (z.2 g)
        rwa [Representation.baseChange_apply, LinearMap.baseChange_eq_lTensor,
          Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply] at hg
      let u : _ →₀ ρ.invariants :=
        { toFun := fun i ↦ ⟨eV z.1 i, hz i⟩
          support := (eV z.1).support
          mem_support_toFun := fun i ↦
            Finsupp.mem_support_iff.trans
            (not_congr ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩) }
      exact ⟨eInv.symm u, Subtype.ext <| eV.injective <| Finsupp.ext fun i ↦ by
        rw [hcomm, LinearEquiv.apply_symm_apply]; rfl⟩
  rw [← (LinearEquiv.ofBijective toInv hbij).finrank_eq, Module.finrank_baseChange]

/-- Unconditional dimension invariance of `H`-invariants under arbitrary field extensions `F / E`
for any subgroup `H ≤ G` and any characteristic. -/
theorem finrank_invariants_comp_baseChange (H : Subgroup G) (ρ : Representation E G V) :
    Module.finrank F (invariants ((ρ.baseChange F).comp H.subtype)) =
      Module.finrank E (invariants (ρ.comp H.subtype)) := by
  rw [← baseChange_comp, finrank_invariants_baseChange]

/-- Unconditional field-extension invariance of `invariantCodim` under arbitrary field extensions
`F / E` in all characteristics. -/
@[simp, grind =] theorem invariantCodim_baseChange (H : Subgroup G) (ρ : Representation E G V) :
    invariantCodim H (ρ.baseChange F) = invariantCodim H ρ := by
  rw [invariantCodim_def, invariantCodim_def, Module.finrank_baseChange,
    finrank_invariants_comp_baseChange]

/-- Unconditional field-extension invariance of the rational Artin conductor in all
characteristics. -/
@[simp, grind =] theorem artinConductorRat_baseChange [Finite G] (G_fil : ℕ → Subgroup G)
    (ρ : Representation E G V) :
    artinConductorRat G_fil (ρ.baseChange F) = artinConductorRat G_fil ρ := by
  simp_rw [artinConductorRat_def, artinConductorNum_def, invariantCodim_baseChange]

/-- Unconditional field-extension invariance of the rational Swan conductor in all
characteristics. -/
@[simp, grind =] theorem swanConductorRat_baseChange [Finite G] (G_fil : ℕ → Subgroup G)
    (ρ : Representation E G V) :
    swanConductorRat G_fil (ρ.baseChange F) = swanConductorRat G_fil ρ := by
  simp_rw [swanConductorRat_def, swanConductorNum_def, invariantCodim_baseChange]

end BaseChangeInvariance

/-! ### Direct-sum additivity -/

section DirectSum

variable {E G V₁ V₂ : Type*} [Field E] [Group G]
  [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
  [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]

/-- The invariant subspace of `ρ₁.prod ρ₂` has dimension equal to the sum of the factor invariant
dimensions. -/
theorem finrank_invariants_prod (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) :
    Module.finrank E (ρ₁.prod ρ₂).invariants =
      Module.finrank E ρ₁.invariants + Module.finrank E ρ₂.invariants := by
  let e : (ρ₁.prod ρ₂).invariants ≃ₗ[E] ρ₁.invariants × ρ₂.invariants :=
    { toFun := fun x ↦ ⟨⟨x.1.1, fun g ↦ congrArg Prod.fst (x.2 g)⟩,
        ⟨x.1.2, fun g ↦ congrArg Prod.snd (x.2 g)⟩⟩
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), fun g ↦ Prod.ext (y.1.2 g) (y.2.2 g)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-- Direct-sum additivity of `invariantCodim H` for finite-dimensional representations. -/
@[simp, grind =] theorem invariantCodim_prod (H : Subgroup G) (ρ₁ : Representation E G V₁)
    (ρ₂ : Representation E G V₂) :
    invariantCodim H (ρ₁.prod ρ₂) = invariantCodim H ρ₁ + invariantCodim H ρ₂ := by
  have hcomp : ((ρ₁.prod ρ₂).comp H.subtype : Representation E H (V₁ × V₂)) =
      Representation.prod (ρ₁.comp H.subtype) (ρ₂.comp H.subtype) := by ext g v <;> rfl
  have h1 := finrank_invariants_le H ρ₁; have h2 := finrank_invariants_le H ρ₂
  rw [invariantCodim_def, invariantCodim_def, invariantCodim_def, hcomp,
    finrank_invariants_prod, Module.finrank_prod]; omega

private theorem artinConductorNum_prod {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil)
    (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) :
    artinConductorNum G_fil (ρ₁.prod ρ₂) =
      artinConductorNum G_fil ρ₁ + artinConductorNum G_fil ρ₂ := by
  obtain ⟨N, hN⟩ := hG.exists_eq_bot
  rw [artinConductorNum_eq_sum_range hG hN, artinConductorNum_eq_sum_range hG hN,
    artinConductorNum_eq_sum_range hG hN, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [invariantCodim_prod, mul_add]

/-- Unconditional direct-sum additivity of the rational Artin conductor `artinConductorRat`. -/
theorem artinConductorRat_prod [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ₁ : Representation E G V₁)
    (ρ₂ : Representation E G V₂) :
    artinConductorRat G_fil (ρ₁.prod ρ₂) =
      artinConductorRat G_fil ρ₁ + artinConductorRat G_fil ρ₂ := by
  rw [artinConductorRat_def, artinConductorRat_def, artinConductorRat_def,
    artinConductorNum_prod hG ρ₁ ρ₂, Nat.cast_add, add_div]

/-- Unconditional direct-sum additivity of the rational Swan conductor `swanConductorRat`. -/
theorem swanConductorRat_prod [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ρ₁ : Representation E G V₁)
    (ρ₂ : Representation E G V₂) :
    swanConductorRat G_fil (ρ₁.prod ρ₂) =
      swanConductorRat G_fil ρ₁ + swanConductorRat G_fil ρ₂ := by
  have hnum : swanConductorNum G_fil (ρ₁.prod ρ₂) =
      swanConductorNum G_fil ρ₁ + swanConductorNum G_fil ρ₂ :=
    artinConductorNum_prod hG.shift_one ρ₁ ρ₂
  rw [swanConductorRat_def, swanConductorRat_def, swanConductorRat_def, hnum, Nat.cast_add, add_div]

end DirectSum

/-! ### Exact-sequence additivity, contragredient duality, and character twists -/

section ExactAndDual

variable {E G : Type*} [Field E] [Group G]

/-- By Lagrange's theorem, if `(|G₀| : E) ≠ 0` and `H ≤ G₀`, then `(|H| : E) ≠ 0` in `E`. -/
theorem natCard_subgroup_cast_ne_zero_of_le {G₀ H : Subgroup G}
    (hcard : (Nat.card G₀ : E) ≠ 0) (hH : H ≤ G₀) : (Nat.card H : E) ≠ 0 := by
  obtain ⟨k, hk⟩ : Nat.card H ∣ Nat.card G₀ := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv]
    exact Subgroup.card_subgroup_dvd_card (H.subgroupOf G₀)
  exact fun hzero ↦ hcard (by rw [hk, Nat.cast_mul, hzero, zero_mul])

/-- When `(|H| : E) ≠ 0`, `ρ.dual` has the same `H`-invariant dimension as `ρ`. -/
theorem finrank_invariants_comp_dual_of_card_ne_zero {V : Type*} [AddCommGroup V] [Module E V]
    {H : Subgroup G} (hcard : (Nat.card H : E) ≠ 0) (ρ : Representation E G V) :
    Module.finrank E (invariants (ρ.dual.comp H.subtype)) =
      Module.finrank E (invariants (ρ.comp H.subtype)) := by
  let _ : Invertible (Nat.card H : E) := invertibleOfNonzero hcard
  exact TauCeti.Representation.finrank_invariants_dual (ρ.comp H.subtype)

private theorem artinConductorNum_dual {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V]
    {G_fil : ℕ → Subgroup G} (hG : IsRamificationFiltration G_fil)
    (hcard : (Nat.card (G_fil 0) : E) ≠ 0) (ρ : Representation E G V) :
    artinConductorNum G_fil ρ.dual = artinConductorNum G_fil ρ := by
  obtain ⟨N, hN⟩ := hG.exists_eq_bot
  rw [artinConductorNum_eq_sum_range hG hN, artinConductorNum_eq_sum_range hG hN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := natCard_subgroup_cast_ne_zero_of_le hcard (hG.antitone (Nat.zero_le i))
  rw [invariantCodim_def, invariantCodim_def, Subspace.dual_finrank_eq,
    finrank_invariants_comp_dual_of_card_ne_zero hi ρ]

/-- Reynolds-averaging exactness of invariants: for a finite group `H` with `(|H| : E) ≠ 0`, any
`H`-equivariant short exact sequence `0 → V₁ → V₂ → V₃ → 0` with `V₂` finite-dimensional induces
additivity of `H`-invariant dimensions `dim V₂^H = dim V₁^H + dim V₃^H`. -/
theorem finrank_invariants_eq_add_of_shortExact_of_card_ne_zero
    {H : Type*} [Group H] [Finite H] (hcard : (Nat.card H : E) ≠ 0)
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂] [AddCommGroup V₃] [Module E V₃]
    {ρ₁ : Representation E H V₁} {ρ₂ : Representation E H V₂} {ρ₃ : Representation E H V₃}
    (ι : IntertwiningMap ρ₁ ρ₂) (π : IntertwiningMap ρ₂ ρ₃)
    (hι : Function.Injective ι) (hexact : Function.Exact ι.toLinearMap π.toLinearMap)
    (hπ : Function.Surjective π) :
    Module.finrank E ρ₂.invariants =
      Module.finrank E ρ₁.invariants + Module.finrank E ρ₃.invariants := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Invertible (Fintype.card H : E) :=
    invertibleOfNonzero (by rwa [← Nat.card_eq_fintype_card])
  let ιInv : ρ₁.invariants →ₗ[E] ρ₂.invariants :=
    (ι.toLinearMap.comp ρ₁.invariants.subtype).codRestrict ρ₂.invariants fun x g ↦ by
      simpa using (IntertwiningMap.isIntertwining ρ₁ ρ₂ ι g x.1).symm.trans (congrArg ι (x.2 g))
  let πInv : ρ₂.invariants →ₗ[E] ρ₃.invariants :=
    (π.toLinearMap.comp ρ₂.invariants.subtype).codRestrict ρ₃.invariants fun x g ↦ by
      simpa using (IntertwiningMap.isIntertwining ρ₂ ρ₃ π g x.1).symm.trans (congrArg π (x.2 g))
  have hιInv : Function.Injective ιInv := fun _ _ hxy ↦ Subtype.ext (hι (congrArg Subtype.val hxy))
  have hπInv : Function.Surjective πInv := fun z ↦ by
    obtain ⟨v₂, hv₂⟩ := hπ z.1
    refine ⟨⟨ρ₂.averageMap v₂, ρ₂.averageMap_invariant v₂⟩, Subtype.ext ?_⟩
    change π (ρ₂.averageMap v₂) = z.1
    rw [π.map_averageMap, hv₂, ρ₃.averageMap_id z.1 z.2]
  have hexactInv : Function.Exact ιInv πInv := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ Subtype.ext ((hexact (ι x.1)).mpr ⟨x.1, rfl⟩)⟩
    obtain ⟨v₁, hv₁⟩ := (hexact y.1).mp (congrArg Subtype.val hy)
    have hv₁Inv : v₁ ∈ ρ₁.invariants := fun g ↦ hι <| by
      rw [IntertwiningMap.isIntertwining ρ₁ ρ₂ ι g v₁]
      change ρ₂ g (ι.toLinearMap v₁) = ι.toLinearMap v₁; rw [hv₁, y.2 g]
    exact ⟨⟨v₁, hv₁Inv⟩, Subtype.ext hv₁⟩
  exact hexactInv.finrank_eq_add hιInv hπInv
section ExactSeq

variable [Finite G] {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
  [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
  [AddCommGroup V₃] [Module E V₃] [FiniteDimensional E V₃]
  {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂} {ρ₃ : Representation E G V₃}

private theorem artinConductorNum_eq_add_of_shortExact {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (hcard : (Nat.card (G_fil 0) : E) ≠ 0)
    (ι : IntertwiningMap ρ₁ ρ₂) (π : IntertwiningMap ρ₂ ρ₃)
    (hι : Function.Injective ι) (hexact : Function.Exact ι.toLinearMap π.toLinearMap)
    (hπ : Function.Surjective π) :
    artinConductorNum G_fil ρ₂ = artinConductorNum G_fil ρ₁ + artinConductorNum G_fil ρ₃ := by
  obtain ⟨N, hN⟩ := hG.exists_eq_bot
  rw [artinConductorNum_eq_sum_range hG hN, artinConductorNum_eq_sum_range hG hN,
    artinConductorNum_eq_sum_range hG hN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := natCard_subgroup_cast_ne_zero_of_le hcard (hG.antitone (Nat.zero_le i))
  have hdimV := hexact.finrank_eq_add hι hπ
  have hιRes : Function.Injective (ι.res (G_fil i).subtype) := by simpa using hι
  have hexRes : Function.Exact (ι.res (G_fil i).subtype).toLinearMap
      (π.res (G_fil i).subtype).toLinearMap := by simpa using hexact
  have hπRes : Function.Surjective (π.res (G_fil i).subtype) := by simpa using hπ
  have hdimInv := finrank_invariants_eq_add_of_shortExact_of_card_ne_zero hi
    (ι.res (G_fil i).subtype) (π.res (G_fil i).subtype) hιRes hexRes hπRes
  have hle1 := finrank_invariants_le (G_fil i) ρ₁
  have hle3 := finrank_invariants_le (G_fil i) ρ₃
  have hcodim : invariantCodim (G_fil i) ρ₂ =
      invariantCodim (G_fil i) ρ₁ + invariantCodim (G_fil i) ρ₃ := by
    rw [invariantCodim_def, invariantCodim_def, invariantCodim_def, hdimV, hdimInv]; omega
  rw [hcodim, mul_add]

/-- Short-exact-sequence additivity of the rational Artin conductor when `(|G_0| : E) ≠ 0`. -/
theorem artinConductorRat_eq_add_of_shortExact {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (hcard : (Nat.card (G_fil 0) : E) ≠ 0)
    (ι : IntertwiningMap ρ₁ ρ₂) (π : IntertwiningMap ρ₂ ρ₃)
    (hι : Function.Injective ι) (hexact : Function.Exact ι.toLinearMap π.toLinearMap)
    (hπ : Function.Surjective π) :
    artinConductorRat G_fil ρ₂ = artinConductorRat G_fil ρ₁ + artinConductorRat G_fil ρ₃ := by
  rw [artinConductorRat_def, artinConductorRat_def, artinConductorRat_def,
    artinConductorNum_eq_add_of_shortExact hG hcard ι π hι hexact hπ, Nat.cast_add, add_div]

/-- Short-exact-sequence additivity of the rational Swan conductor when `(|G_0| : E) ≠ 0`. -/
theorem swanConductorRat_eq_add_of_shortExact {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (hcard : (Nat.card (G_fil 0) : E) ≠ 0)
    (ι : IntertwiningMap ρ₁ ρ₂) (π : IntertwiningMap ρ₂ ρ₃)
    (hι : Function.Injective ι) (hexact : Function.Exact ι.toLinearMap π.toLinearMap)
    (hπ : Function.Surjective π) :
    swanConductorRat G_fil ρ₂ = swanConductorRat G_fil ρ₁ + swanConductorRat G_fil ρ₃ := by
  have hnum : swanConductorNum G_fil ρ₂ =
      swanConductorNum G_fil ρ₁ + swanConductorNum G_fil ρ₃ :=
    artinConductorNum_eq_add_of_shortExact hG.shift_one
      (natCard_subgroup_cast_ne_zero_of_le hcard (hG.antitone (Nat.zero_le 1))) ι π hι hexact hπ
  rw [swanConductorRat_def, swanConductorRat_def, swanConductorRat_def, hnum, Nat.cast_add, add_div]

/-- Characteristic-zero specialization: `artinConductorRat` is additive along every `G`-equivariant
short exact sequence when `[CharZero E]`. -/
theorem artinConductorRat_eq_add_of_shortExact_charZero [CharZero E] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ι : IntertwiningMap ρ₁ ρ₂) (π : IntertwiningMap ρ₂ ρ₃)
    (hι : Function.Injective ι) (hexact : Function.Exact ι.toLinearMap π.toLinearMap)
    (hπ : Function.Surjective π) :
    artinConductorRat G_fil ρ₂ = artinConductorRat G_fil ρ₁ + artinConductorRat G_fil ρ₃ :=
  artinConductorRat_eq_add_of_shortExact hG
    (Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne') ι π hι hexact hπ

/-- Characteristic-zero specialization: `swanConductorRat` is additive along every `G`-equivariant
short exact sequence when `[CharZero E]`. -/
theorem swanConductorRat_eq_add_of_shortExact_charZero [CharZero E] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) (ι : IntertwiningMap ρ₁ ρ₂) (π : IntertwiningMap ρ₂ ρ₃)
    (hι : Function.Injective ι) (hexact : Function.Exact ι.toLinearMap π.toLinearMap)
    (hπ : Function.Surjective π) :
    swanConductorRat G_fil ρ₂ = swanConductorRat G_fil ρ₁ + swanConductorRat G_fil ρ₃ :=
  swanConductorRat_eq_add_of_shortExact hG
    (Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne') ι π hι hexact hπ

end ExactSeq
section DualRat

variable [Finite G] {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {G_fil : ℕ → Subgroup G}

/-- Contragredient symmetry of the rational Artin conductor when `(|G_0| : E) ≠ 0`. -/
theorem artinConductorRat_dual (hG : IsRamificationFiltration G_fil)
    (hcard : (Nat.card (G_fil 0) : E) ≠ 0) (ρ : Representation E G V) :
    artinConductorRat G_fil ρ.dual = artinConductorRat G_fil ρ := by
  rw [artinConductorRat_def, artinConductorRat_def, artinConductorNum_dual hG hcard ρ]

/-- Contragredient symmetry of the rational Swan conductor when `(|G_0| : E) ≠ 0`. -/
theorem swanConductorRat_dual (hG : IsRamificationFiltration G_fil)
    (hcard : (Nat.card (G_fil 0) : E) ≠ 0) (ρ : Representation E G V) :
    swanConductorRat G_fil ρ.dual = swanConductorRat G_fil ρ := by
  have hnum : swanConductorNum G_fil ρ.dual = swanConductorNum G_fil ρ :=
    artinConductorNum_dual hG.shift_one
      (natCard_subgroup_cast_ne_zero_of_le hcard (hG.antitone (Nat.zero_le 1))) ρ
  rw [swanConductorRat_def, swanConductorRat_def, hnum]

/-- Characteristic-zero contragredient symmetry of the rational Artin conductor. -/
theorem artinConductorRat_dual_charZero [CharZero E]
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    artinConductorRat G_fil ρ.dual = artinConductorRat G_fil ρ :=
  artinConductorRat_dual hG (Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne') ρ

/-- Characteristic-zero contragredient symmetry of the rational Swan conductor. -/
theorem swanConductorRat_dual_charZero [CharZero E]
    (hG : IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    swanConductorRat G_fil ρ.dual = swanConductorRat G_fil ρ :=
  swanConductorRat_dual hG (Nat.cast_ne_zero.mpr (natCard_subgroup_pos (G_fil 0)).ne') ρ

end DualRat

end ExactAndDual

section CharacterTwist

variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]

/-- If `H ≤ χ.ker`, twisting `ρ` by `χ` leaves `invariantCodim H` unchanged. -/
theorem invariantCodim_charTwist_of_le_ker {χ : G →* Eˣ} {H : Subgroup G} (hH : H ≤ χ.ker)
    (ρ : Representation E G V) : invariantCodim H (charTwist χ ρ) = invariantCodim H ρ := by
  have hcomp : (charTwist χ ρ).comp H.subtype = ρ.comp H.subtype := by
    ext ⟨g, hg⟩ v; have hg1 : χ g = 1 := hH hg; simp [hg1]
  rw [invariantCodim_def, invariantCodim_def, hcomp]

variable [FiniteDimensional E V]

private theorem artinConductorNum_charTwist_of_le_ker {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) {χ : G →* Eˣ} (hχ : G_fil 0 ≤ χ.ker)
    (ρ : Representation E G V) :
    artinConductorNum G_fil (charTwist χ ρ) = artinConductorNum G_fil ρ := by
  obtain ⟨N, hN⟩ := hG.exists_eq_bot
  rw [artinConductorNum_eq_sum_range hG hN, artinConductorNum_eq_sum_range hG hN]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [invariantCodim_charTwist_of_le_ker ((hG.antitone (Nat.zero_le i)).trans hχ) ρ]

/-- Tame character-twist invariance of the rational Swan conductor when `G_1 ≤ ker(χ)`. -/
theorem swanConductorRat_charTwist_of_le_ker [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) {χ : G →* Eˣ} (hχ : G_fil 1 ≤ χ.ker)
    (ρ : Representation E G V) :
    swanConductorRat G_fil (charTwist χ ρ) = swanConductorRat G_fil ρ := by
  have hnum : swanConductorNum G_fil (charTwist χ ρ) = swanConductorNum G_fil ρ :=
    artinConductorNum_charTwist_of_le_ker hG.shift_one hχ ρ
  rw [swanConductorRat_def, swanConductorRat_def, hnum]

/-- Unramified character-twist invariance of the rational Artin conductor when `G_0 ≤ ker(χ)`. -/
theorem artinConductorRat_charTwist_of_le_ker [Finite G] {G_fil : ℕ → Subgroup G}
    (hG : IsRamificationFiltration G_fil) {χ : G →* Eˣ} (hχ : G_fil 0 ≤ χ.ker)
    (ρ : Representation E G V) :
    artinConductorRat G_fil (charTwist χ ρ) = artinConductorRat G_fil ρ := by
  rw [artinConductorRat_def, artinConductorRat_def, artinConductorNum_charTwist_of_le_ker hG hχ ρ]

end CharacterTwist

/-! ### Local-field Artin and Swan conductors and Hasse–Arf rank-one integrality bridge -/

section LinearCharacterCodim

variable {E G : Type*} [Field E] [Group G]

/-- For a linear character `χ : G →* Eˣ` and subgroup `H ≤ G`, the `H`-invariant codimension of the
rank-one representation `ofLinearCharacter χ` is `0` when `H ≤ χ.ker` and `1` otherwise. -/
theorem invariantCodim_ofLinearCharacter (H : Subgroup G) (χ : G →* Eˣ) [Decidable (H ≤ χ.ker)] :
    invariantCodim H (ofLinearCharacter χ) = if H ≤ χ.ker then 0 else 1 := by
  split_ifs with hH
  · exact (invariantCodim_eq_zero_iff H _).mpr fun g hg ↦
      LinearMap.ext fun x ↦ by simp [ofLinearCharacter_apply, MonoidHom.mem_ker.mp (hH hg)]
  · have hbot : invariants ((ofLinearCharacter χ).comp H.subtype) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx; by_contra hx0
      exact hH fun g hg ↦ Units.ext <| mul_right_cancel₀ hx0
        (by simpa [ofLinearCharacter_apply] using hx ⟨g, hg⟩)
    rw [invariantCodim_def, hbot, finrank_bot, Module.finrank_self, Nat.sub_zero]

end LinearCharacterCodim

section LocalFieldBridge

open TauCeti.LocalFieldsRamification

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- The `ℕ`-indexed lower ramification filtration `i ↦ G_i(L / K)` on `Gal(L/K)` for a finite
extension `L / K` of nonarchimedean local fields (`TauCeti.LocalFieldsRamification`). -/
noncomputable def localLowerFiltration (i : ℕ) : Subgroup (L ≃ₐ[K] L) :=
  lowerRamificationGroup K L i

/-- Definitional identification of `localLowerFiltration K L i` with
`lowerRamificationGroup K L i`. -/
theorem localLowerFiltration_def (i : ℕ) :
    localLowerFiltration K L i = lowerRamificationGroup K L i := (rfl)

/-- The `0`-th step of `localLowerFiltration K L` is the inertia group
`lowerRamificationGroup K L 0`. -/
@[simp, grind =] theorem localLowerFiltration_zero :
    localLowerFiltration K L 0 = lowerRamificationGroup K L 0 := (rfl)

/-- The lower ramification subgroups `i ↦ G_i(L / K)` of a finite extension of nonarchimedean
local fields form a ramification filtration (`IsRamificationFiltration`). -/
theorem isRamificationFiltration_localLowerFiltration :
    IsRamificationFiltration (localLowerFiltration K L) :=
  let ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  ⟨fun _ _ hij ↦ lowerRamificationGroup_antitone K L (Nat.cast_le.mpr hij), N, hN N le_rfl⟩

/-- The local rational Artin conductor `f_ℚ(L / K, ρ)` of a representation `ρ` of `Gal(L / K)`. -/
noncomputable def localArtinConductorRat {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E (L ≃ₐ[K] L) V) : ℚ := artinConductorRat (localLowerFiltration K L) ρ

/-- Definitional expansion of `localArtinConductorRat K L ρ` via `localLowerFiltration K L`. -/
theorem localArtinConductorRat_def {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E (L ≃ₐ[K] L) V) :
    localArtinConductorRat K L ρ = artinConductorRat (localLowerFiltration K L) ρ := (rfl)

/-- The local rational Swan conductor `sw_ℚ(L / K, ρ)` of a representation `ρ` of `Gal(L / K)`. -/
noncomputable def localSwanConductorRat {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E (L ≃ₐ[K] L) V) : ℚ := swanConductorRat (localLowerFiltration K L) ρ

/-- Definitional expansion of `localSwanConductorRat K L ρ` via `localLowerFiltration K L`. -/
theorem localSwanConductorRat_def {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E (L ≃ₐ[K] L) V) :
    localSwanConductorRat K L ρ = swanConductorRat (localLowerFiltration K L) ρ := (rfl)
section AbelianHasseArf

variable [IsAbelianGalois K L] {E : Type*} [Field E]

/-- **Hasse–Arf Rank-One Scaled Bridge**: for an abelian Galois extension `L / K` of
nonarchimedean local fields and `χ : Gal(L / K) →* Eˣ`, the scaled Artin conductor of
`ofLinearCharacter χ` equals `f(L / K, χ) * |G_0(L / K)|`. -/
theorem artinConductorNum_localLowerFiltration_ofLinearCharacter (χ : (L ≃ₐ[K] L) →* Eˣ) :
    artinConductorNum (localLowerFiltration K L) (ofLinearCharacter χ) =
      artinConductorExponent K L χ * Nat.card (lowerRamificationGroup K L 0) := by
  classical
  rw [artinConductorExponent_mul_card_lowerRamificationGroup_zero, artinConductorNum_def]
  simp only [finsum_eq_if]
  refine finsum_congr fun i ↦ ?_
  rw [localLowerFiltration_def, invariantCodim_ofLinearCharacter]; split_ifs <;> simp

/-- **Hasse–Arf Rank-One Rational Bridge**: for an abelian Galois extension `L / K` of
nonarchimedean local fields and `χ : Gal(L / K) →* Eˣ`, `localArtinConductorRat` of
`ofLinearCharacter χ` equals `(artinConductorExponent K L χ : ℚ)`. -/
@[simp, grind =] theorem localArtinConductorRat_ofLinearCharacter (χ : (L ≃ₐ[K] L) →* Eˣ) :
    localArtinConductorRat K L (ofLinearCharacter χ) = (artinConductorExponent K L χ : ℚ) := by
  have hpos : (Nat.card (lowerRamificationGroup K L 0) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_subgroup_pos _).ne'
  rw [localArtinConductorRat_def, artinConductorRat_def,
    artinConductorNum_localLowerFiltration_ofLinearCharacter K L χ,
    localLowerFiltration_zero, Nat.cast_mul, mul_div_cancel_right₀ _ hpos]

/-- **Hasse–Arf Rank-One Swan Integrality**: for an abelian Galois extension `L / K` of
nonarchimedean local fields and `χ : Gal(L / K) →* Eˣ`, `localSwanConductorRat` of
`ofLinearCharacter χ` is a nonnegative integer. -/
theorem exists_nat_eq_localSwanConductorRat_ofLinearCharacter (χ : (L ≃ₐ[K] L) →* Eˣ) :
    ∃ n : ℕ, (n : ℚ) = localSwanConductorRat K L (ofLinearCharacter χ) := by
  have hdecomp : (artinConductorExponent K L χ : ℚ) =
      (tameDefect (localLowerFiltration K L 0) (ofLinearCharacter χ) : ℚ) +
        localSwanConductorRat K L (ofLinearCharacter χ) := by
    rw [← localArtinConductorRat_ofLinearCharacter K L χ, localArtinConductorRat_def,
      localSwanConductorRat_def,
      artinConductorRat_eq_tameDefect_add_swanConductorRat
        (isRamificationFiltration_localLowerFiltration K L)]
  have hnonneg : 0 ≤ localSwanConductorRat K L (ofLinearCharacter χ) := by
    rw [localSwanConductorRat_def]; exact swanConductorRat_nonneg _ _
  have hle : tameDefect (localLowerFiltration K L 0) (ofLinearCharacter χ) ≤
      artinConductorExponent K L χ := by
    exact_mod_cast (by linarith :
      (tameDefect (localLowerFiltration K L 0) (ofLinearCharacter χ) : ℚ) ≤
        (artinConductorExponent K L χ : ℚ))
  exact ⟨artinConductorExponent K L χ -
      tameDefect (localLowerFiltration K L 0) (ofLinearCharacter χ),
    by rw [Nat.cast_sub hle]; linarith⟩

end AbelianHasseArf

end LocalFieldBridge

/-! ### Explicit `Multiplicative (ZMod 2)` witnesses separating ramification regimes -/

section ZModTwoWitnesses

/-- The tame ramification filtration on `Multiplicative (ZMod 2)`: `G_0 = ⊤`, `G_{n+1} = ⊥`. -/
def zmodTwoTameFiltration : ℕ → Subgroup (Multiplicative (ZMod 2)) :=
  fun i ↦ if i = 0 then ⊤ else ⊥

/-- At index `0`, `zmodTwoTameFiltration` equals `⊤`. -/
@[simp, grind =] theorem zmodTwoTameFiltration_zero : zmodTwoTameFiltration 0 = ⊤ := (rfl)

/-- At every positive index `n + 1`, `zmodTwoTameFiltration` equals `⊥`. -/
@[simp, grind =] theorem zmodTwoTameFiltration_succ (n : ℕ) :
    zmodTwoTameFiltration (n + 1) = ⊥ := (rfl)

/-- `zmodTwoTameFiltration` is a valid ramification filtration on `Multiplicative (ZMod 2)`. -/
theorem isRamificationFiltration_zmodTwoTameFiltration :
    IsRamificationFiltration zmodTwoTameFiltration :=
  ⟨fun i j hij ↦ by
    cases j with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; exact le_rfl
    | succ _ => exact bot_le, 1, rfl⟩

/-- The wild ramification filtration on `Multiplicative (ZMod 2)`: `G_0 = G_1 = ⊤`,
`G_{n+2} = ⊥`. -/
def zmodTwoWildFiltration : ℕ → Subgroup (Multiplicative (ZMod 2)) :=
  fun i ↦ if i < 2 then ⊤ else ⊥

/-- At index `0`, `zmodTwoWildFiltration` equals `⊤`. -/
@[simp, grind =] theorem zmodTwoWildFiltration_zero : zmodTwoWildFiltration 0 = ⊤ := (rfl)

/-- At index `1`, `zmodTwoWildFiltration` equals `⊤`. -/
@[simp, grind =] theorem zmodTwoWildFiltration_one : zmodTwoWildFiltration 1 = ⊤ := (rfl)

/-- At every index `n + 2`, `zmodTwoWildFiltration` equals `⊥`. -/
@[simp, grind =] theorem zmodTwoWildFiltration_add_two (n : ℕ) :
    zmodTwoWildFiltration (n + 2) = ⊥ := by simp [zmodTwoWildFiltration]

/-- `zmodTwoWildFiltration` is a valid ramification filtration on `Multiplicative (ZMod 2)`. -/
theorem isRamificationFiltration_zmodTwoWildFiltration :
    IsRamificationFiltration zmodTwoWildFiltration :=
  ⟨fun i j hij ↦ by
    dsimp [zmodTwoWildFiltration]; split_ifs with hj hi
    · exact le_rfl
    · omega
    · exact bot_le
    · exact le_rfl, 2, rfl⟩

/-- The constant full filtration `i ↦ ⊤` on `Multiplicative (ZMod 2)`, failing eventual
triviality. -/
def zmodTwoConstantTopFiltration : ℕ → Subgroup (Multiplicative (ZMod 2)) := fun _ ↦ ⊤

/-- At every index `i`, `zmodTwoConstantTopFiltration i` equals `⊤`. -/
@[simp, grind =] theorem zmodTwoConstantTopFiltration_apply (i : ℕ) :
    zmodTwoConstantTopFiltration i = ⊤ := (rfl)

/-- `zmodTwoConstantTopFiltration` is *not* a ramification filtration on
`Multiplicative (ZMod 2)`. -/
theorem not_isRamificationFiltration_zmodTwoConstantTopFiltration :
    ¬ IsRamificationFiltration zmodTwoConstantTopFiltration := fun ⟨_, _, hN⟩ ↦ top_ne_bot hN

/-- Positive and negative witnesses for `IsRamificationFiltration` on `Multiplicative (ZMod 2)`. -/
theorem exists_and_not_isRamificationFiltration_zmodTwo :
    (∃ G_fil : ℕ → Subgroup (Multiplicative (ZMod 2)), IsRamificationFiltration G_fil) ∧
      (∃ G_fil : ℕ → Subgroup (Multiplicative (ZMod 2)), ¬ IsRamificationFiltration G_fil) :=
  ⟨⟨zmodTwoTameFiltration, isRamificationFiltration_zmodTwoTameFiltration⟩,
    ⟨zmodTwoConstantTopFiltration, not_isRamificationFiltration_zmodTwoConstantTopFiltration⟩⟩

/-- `zmodTwoSignCharacterRat` is nontrivial on `⊤ : Subgroup (Multiplicative (ZMod 2))`. -/
theorem not_top_le_ker_zmodTwoSignCharacterRat :
    ¬ (⊤ : Subgroup (Multiplicative (ZMod 2))) ≤ zmodTwoSignCharacterRat.ker := fun h ↦ by
  have hmem : zmodTwoSignCharacterRat (Multiplicative.ofAdd 1) = 1 :=
    h (Subgroup.mem_top (Multiplicative.ofAdd 1))
  rw [zmodTwoSignCharacterRat_ofAdd_one] at hmem
  have hval : (-1 : ℚ) = 1 := congrArg Units.val hmem; norm_num at hval

/-- Unramified regime witness: `f_ℚ = 0` for the trivial `ℚ`-representation under
`zmodTwoTameFiltration`. -/
@[simp, grind =] theorem artinConductorRat_zmodTwoTame_trivial :
    artinConductorRat zmodTwoTameFiltration
      (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ) = 0 :=
  (artinConductorRat_eq_zero_iff isRamificationFiltration_zmodTwoTameFiltration _).mpr
    fun _ _ ↦ rfl

/-- Unramified regime witness: `sw_ℚ = 0` for the trivial `ℚ`-representation under
`zmodTwoTameFiltration`. -/
@[simp, grind =] theorem swanConductorRat_zmodTwoTame_trivial :
    swanConductorRat zmodTwoTameFiltration
      (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ) = 0 :=
  (swanConductorRat_eq_zero_iff isRamificationFiltration_zmodTwoTameFiltration _).mpr bot_le

/-- Tame regime witness: `sw_ℚ = 0` for `ofLinearCharacter zmodTwoSignCharacterRat` under
`zmodTwoTameFiltration`. -/
@[simp, grind =] theorem swanConductorRat_zmodTwoTame_sign :
    swanConductorRat zmodTwoTameFiltration (ofLinearCharacter zmodTwoSignCharacterRat) = 0 :=
  (swanConductorRat_eq_zero_iff isRamificationFiltration_zmodTwoTameFiltration _).mpr bot_le

/-- Tame regime witness: `f_ℚ = 1` for `ofLinearCharacter zmodTwoSignCharacterRat` under
`zmodTwoTameFiltration`. -/
@[simp, grind =] theorem artinConductorRat_zmodTwoTame_sign :
    artinConductorRat zmodTwoTameFiltration (ofLinearCharacter zmodTwoSignCharacterRat) = 1 := by
  classical
  rw [artinConductorRat_eq_tameDefect_add_swanConductorRat
      isRamificationFiltration_zmodTwoTameFiltration,
    swanConductorRat_zmodTwoTame_sign, add_zero, tameDefect_def, zmodTwoTameFiltration_zero,
    invariantCodim_ofLinearCharacter, ite_eq_right not_top_le_ker_zmodTwoSignCharacterRat,
    Nat.cast_one]

/-- Wild regime witness: `tameDefect = 1` for `ofLinearCharacter zmodTwoSignCharacterRat` under
`zmodTwoWildFiltration`. -/
theorem tameDefect_zmodTwoWild_sign :
    tameDefect (zmodTwoWildFiltration 0) (ofLinearCharacter zmodTwoSignCharacterRat) = 1 := by
  classical
  rw [tameDefect_def, zmodTwoWildFiltration_zero, invariantCodim_ofLinearCharacter,
    ite_eq_right not_top_le_ker_zmodTwoSignCharacterRat]

/-- Wild regime witness: `sw_ℚ = 1` for `ofLinearCharacter zmodTwoSignCharacterRat` under
`zmodTwoWildFiltration`. -/
@[simp, grind =] theorem swanConductorRat_zmodTwoWild_sign :
    swanConductorRat zmodTwoWildFiltration (ofLinearCharacter zmodTwoSignCharacterRat) = 1 := by
  classical
  have hN : zmodTwoWildFiltration 2 = ⊥ := zmodTwoWildFiltration_add_two 0
  have hcard : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
    rw [Subgroup.card_top]; simp
  rw [swanConductorRat_def,
    swanConductorNum_eq_sum_range isRamificationFiltration_zmodTwoWildFiltration hN,
    Finset.sum_range_succ, Finset.sum_range_one, zmodTwoWildFiltration_zero,
    zmodTwoWildFiltration_one, zmodTwoWildFiltration_add_two, invariantCodim_bot, mul_zero,
    add_zero, invariantCodim_ofLinearCharacter,
    ite_eq_right not_top_le_ker_zmodTwoSignCharacterRat,
    mul_one, hcard]
  norm_num

/-- Wild regime witness: `f_ℚ = 2` for `ofLinearCharacter zmodTwoSignCharacterRat` under
`zmodTwoWildFiltration`. -/
@[simp, grind =] theorem artinConductorRat_zmodTwoWild_sign :
    artinConductorRat zmodTwoWildFiltration (ofLinearCharacter zmodTwoSignCharacterRat) = 2 := by
  rw [artinConductorRat_eq_tameDefect_add_swanConductorRat
      isRamificationFiltration_zmodTwoWildFiltration,
    tameDefect_zmodTwoWild_sign, swanConductorRat_zmodTwoWild_sign]
  norm_num

end ZModTwoWitnesses

end Representation
