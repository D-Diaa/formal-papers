module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Filtered Right Inverses of Linear Maps

Given a linear map `I : W →ₗ[K] V` between modules over a division ring `K` and two antitone
flags `W_flag : Fin (m + 1) → Submodule K W` and `N_flag : Fin (m + 1) → Submodule K V` satisfying
`(W_flag k).map I = N_flag k` for every `k : Fin (m + 1)` (or more generally
`N_flag k ≤ (W_flag k).map I`), this module constructs a filtered linear right inverse
`R : N_flag 0 →ₗ[K] W_flag 0` such that `I (R v) = v` for all `v : N_flag 0` and
`(R v : W) ∈ W_flag k` whenever `(v : V) ∈ N_flag k`.

The proof proceeds by induction on `m` without finite-dimensionality assumptions: in the step case,
the induction hypothesis lifts the tail flag on `N_flag 1`, a direct-sum complement `X` of
`(N_flag 1).comap (N_flag 0).subtype` inside `N_flag 0` is chosen via `Submodule.exists_isCompl`,
and an arbitrary right inverse on `N_flag 0` (from `LinearMap.exists_rightInverse_of_surjective`)
is spliced on `X` with the tail lift via `LinearMap.ofIsCompl`.

When `W_flag 0 = ⊤` and `N_flag 0 = ⊤` (or merely `N_flag 0 = ⊤`), `R` descends to an
ambient-space linear right inverse `V →ₗ[K] W` satisfying `I.comp R = LinearMap.id` and
`(N_flag k).map R ≤ W_flag k` for every `k`. Sharpness is proved over arbitrary semirings by
showing `N_flag k ≤ (W_flag k).map I` is necessary, alongside concrete positive and negative
witnesses between `Fin 3 → ℝ` and `Fin 2 → ℝ`.

## Main declarations

* `LinearMap.le_map_of_exists_rightInverse_filtered`,
  `LinearMap.le_map_of_rightInverse_of_map_le`: necessity of `N_flag k ≤ (W_flag k).map I` for
  any filtered right inverse over an arbitrary semiring.
* `LinearMap.exists_rightInverse_filtered`: existence of a filtered right inverse
  `R : N_flag 0 →ₗ[K] W_flag 0` over a division ring when `(W_flag k).map I = N_flag k`.
* `LinearMap.exists_rightInverse_filtered_of_le_map`,
  `LinearMap.exists_rightInverse_filtered_iff`: sharp necessary and sufficient characterization
  `∀ k, N_flag k ≤ (W_flag k).map I` over a division ring.
* `LinearMap.exists_rightInverse_filtered_top`,
  `LinearMap.exists_rightInverse_filtered_of_eq_top`,
  `LinearMap.exists_rightInverse_filtered_top_iff`: ambient-space filtered right inverses
  `R : V →ₗ[K] W` when `W_flag 0 = ⊤` and `N_flag 0 = ⊤` (or `N_flag 0 = ⊤`).
* `LinearMap.exists_rightInverse_filtered_fin_three_fin_two_real`,
  `LinearMap.exists_not_rightInverse_filtered_fin_three_fin_two_real`: concrete positive and
  negative non-vacuity and sharpness witnesses between `Fin 3 → ℝ` and `Fin 2 → ℝ`.
-/

@[expose] public section

namespace LinearMap

section SemiringNecessity

variable {R W V : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
  [AddCommMonoid V] [Module R V]

/-- If a linear map `I : W →ₗ[R] V` admits a filtered right inverse `R : N_flag 0 →ₗ[R] W_flag 0`
for an antitone flag `N_flag`, then `N_flag k ≤ (W_flag k).map I` for every `k`. -/
theorem le_map_of_exists_rightInverse_filtered (I : W →ₗ[R] V) {m : ℕ}
    (W_flag : Fin (m + 1) → Submodule R W) (N_flag : Fin (m + 1) → Submodule R V)
    (hN : Antitone N_flag) (R : N_flag 0 →ₗ[R] W_flag 0)
    (hinv : ∀ v : N_flag 0, I (R v) = v)
    (hmem : ∀ (k : Fin (m + 1)) (v : N_flag 0), (v : V) ∈ N_flag k → (R v : W) ∈ W_flag k) :
    ∀ k : Fin (m + 1), N_flag k ≤ (W_flag k).map I := by
  intro k y hy
  let v : N_flag 0 := ⟨y, hN (Fin.zero_le k) hy⟩
  exact ⟨(R v : W), hmem k v hy, hinv v⟩

/-- If `R : V →ₗ[R] W` is a right inverse of `I : W →ₗ[R] V` mapping each `N_flag k` into
`W_flag k`, then `N_flag k ≤ (W_flag k).map I` for every `k`. -/
theorem le_map_of_rightInverse_of_map_le (I : W →ₗ[R] V) {m : ℕ}
    (W_flag : Fin (m + 1) → Submodule R W) (N_flag : Fin (m + 1) → Submodule R V)
    (R : V →ₗ[R] W) (hinv : I.comp R = LinearMap.id)
    (hmem : ∀ k : Fin (m + 1), (N_flag k).map R ≤ W_flag k) :
    ∀ k : Fin (m + 1), N_flag k ≤ (W_flag k).map I := by
  intro k y hy
  exact ⟨R y, hmem k (Submodule.mem_map_of_mem hy), DFunLike.congr_fun hinv y⟩

end SemiringNecessity

section DivisionRingFiltered

variable {K W V : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V]

private lemma exists_rightInverse_on_submodule (I : W →ₗ[K] V) (W₀ : Submodule K W)
    (N₀ : Submodule K V) (hmap : W₀.map I = N₀) :
    ∃ E : N₀ →ₗ[K] W₀, ∀ v : N₀, I (E v) = v := by
  let I₀ : W₀ →ₗ[K] N₀ :=
    (I.comp W₀.subtype).codRestrict N₀ fun w ↦ hmap ▸ Submodule.mem_map_of_mem w.2
  have hrange : LinearMap.range I₀ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, hy⟩
    rw [← hmap, Submodule.mem_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨E, hE⟩ := I₀.exists_rightInverse_of_surjective hrange
  exact ⟨E, fun v ↦ congrArg Subtype.val (DFunLike.congr_fun hE v)⟩

/-- **Filtered right inverse lemma**: over a division ring `K`, given a linear map `I : W →ₗ[K] V`
and antitone flags `W_flag : Fin (m + 1) → Submodule K W` and
`N_flag : Fin (m + 1) → Submodule K V` satisfying `(W_flag k).map I = N_flag k` for every `k`,
there exists a linear map `R : N_flag 0 →ₗ[K] W_flag 0` such that `I (R v) = v` for all
`v : N_flag 0` and `(R v : W) ∈ W_flag k` whenever `(v : V) ∈ N_flag k`. -/
theorem exists_rightInverse_filtered (I : W →ₗ[K] V) {m : ℕ}
    (W_flag : Fin (m + 1) → Submodule K W) (N_flag : Fin (m + 1) → Submodule K V)
    (hW : Antitone W_flag) (hN : Antitone N_flag)
    (hmap : ∀ k : Fin (m + 1), (W_flag k).map I = N_flag k) :
    ∃ R : N_flag 0 →ₗ[K] W_flag 0,
      (∀ v : N_flag 0, I (R v) = v) ∧
      (∀ (k : Fin (m + 1)) (v : N_flag 0), (v : V) ∈ N_flag k → (R v : W) ∈ W_flag k) := by
  induction m with
  | zero =>
    obtain ⟨E₀, hE₀⟩ := exists_rightInverse_on_submodule I (W_flag 0) (N_flag 0) (hmap 0)
    refine ⟨E₀, hE₀, fun k v _ ↦ ?_⟩
    rw [Fin.eq_zero k]
    exact (E₀ v).2
  | succ m ih =>
    let i₁ : Fin (m + 2) := (0 : Fin (m + 1)).succ
    let W_tail : Fin (m + 1) → Submodule K W := fun k ↦ W_flag k.succ
    let N_tail : Fin (m + 1) → Submodule K V := fun k ↦ N_flag k.succ
    have hW_tail : Antitone W_tail := fun _ _ h ↦ hW (Fin.succ_le_succ_iff.mpr h)
    have hN_tail : Antitone N_tail := fun _ _ h ↦ hN (Fin.succ_le_succ_iff.mpr h)
    obtain ⟨R_tail, hR_tail_inv, hR_tail_mem⟩ :=
      ih W_tail N_tail hW_tail hN_tail fun k ↦ hmap k.succ
    let N₁' : Submodule K (N_flag 0) := (N_flag i₁).comap (N_flag 0).subtype
    obtain ⟨X, hN₁X⟩ := Submodule.exists_isCompl N₁'
    obtain ⟨E₀, hE₀⟩ := exists_rightInverse_on_submodule I (W_flag 0) (N_flag 0) (hmap 0)
    let toN₁ : N₁' →ₗ[K] N_flag i₁ :=
      { toFun := fun v ↦ ⟨(v : N_flag 0).1, v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let ψ : N₁' →ₗ[K] W_flag 0 :=
      (Submodule.inclusion (hW (Fin.zero_le i₁))).comp (R_tail.comp toN₁)
    let φ : X →ₗ[K] W_flag 0 := E₀.comp X.subtype
    let R : N_flag 0 →ₗ[K] W_flag 0 := LinearMap.ofIsCompl hN₁X ψ φ
    refine ⟨R, fun v ↦ ?_, fun k v hv ↦ ?_⟩
    · obtain ⟨u, w, huv, -⟩ := Submodule.existsUnique_add_of_isCompl hN₁X v
      rw [← huv, map_add, LinearMap.ofIsCompl_apply_left, LinearMap.ofIsCompl_apply_right]
      have hIu : I (ψ u) = ((u : N_flag 0) : V) := hR_tail_inv (toN₁ u)
      have hIw : I (φ w) = ((w : N_flag 0) : V) := hE₀ (w : N_flag 0)
      change I (((ψ u + φ w : W_flag 0) : W)) = ((u + w : N_flag 0) : V)
      rw [Submodule.coe_add, map_add, hIu, hIw, Submodule.coe_add]
    · cases k using Fin.cases with
      | zero => exact (R v).2
      | succ j =>
        have hv₁ : v ∈ N₁' := hN (Fin.succ_le_succ_iff.mpr (Fin.zero_le j)) hv
        have hRv : R v = ψ ⟨v, hv₁⟩ := LinearMap.ofIsCompl_apply_left hN₁X ⟨v, hv₁⟩
        rw [hRv]
        exact hR_tail_mem j (toN₁ ⟨v, hv₁⟩) hv

/-- Filtered right inverse existence under the sharp inclusion hypothesis
`∀ k, N_flag k ≤ (W_flag k).map I` over a division ring. -/
theorem exists_rightInverse_filtered_of_le_map (I : W →ₗ[K] V) {m : ℕ}
    (W_flag : Fin (m + 1) → Submodule K W) (N_flag : Fin (m + 1) → Submodule K V)
    (hW : Antitone W_flag) (hN : Antitone N_flag)
    (hle : ∀ k : Fin (m + 1), N_flag k ≤ (W_flag k).map I) :
    ∃ R : N_flag 0 →ₗ[K] W_flag 0,
      (∀ v : N_flag 0, I (R v) = v) ∧
      (∀ (k : Fin (m + 1)) (v : N_flag 0), (v : V) ∈ N_flag k → (R v : W) ∈ W_flag k) := by
  let W'_flag : Fin (m + 1) → Submodule K W := fun k ↦ W_flag k ⊓ (N_flag k).comap I
  have hW' : Antitone W'_flag :=
    fun _ _ hij ↦ inf_le_inf (hW hij) (Submodule.comap_mono (hN hij))
  have hmap' : ∀ k : Fin (m + 1), (W'_flag k).map I = N_flag k := by
    intro k
    apply le_antisymm
    · rintro _ ⟨w, ⟨_, hwN⟩, rfl⟩
      exact hwN
    · intro y hyN
      obtain ⟨w, hwW, rfl⟩ := hle k hyN
      exact ⟨w, ⟨hwW, hyN⟩, rfl⟩
  obtain ⟨R', hR'_inv, hR'_mem⟩ := exists_rightInverse_filtered I W'_flag N_flag hW' hN hmap'
  refine ⟨(Submodule.inclusion (inf_le_left : W'_flag 0 ≤ W_flag 0)).comp R', hR'_inv, ?_⟩
  intro k v hv
  exact (hR'_mem k v hv).1

/-- Over a division ring, antitone flags `W_flag` and `N_flag` admit a filtered right inverse
`R : N_flag 0 →ₗ[K] W_flag 0` if and only if `N_flag k ≤ (W_flag k).map I` for every `k`. -/
theorem exists_rightInverse_filtered_iff (I : W →ₗ[K] V) {m : ℕ}
    (W_flag : Fin (m + 1) → Submodule K W) (N_flag : Fin (m + 1) → Submodule K V)
    (hW : Antitone W_flag) (hN : Antitone N_flag) :
    (∃ R : N_flag 0 →ₗ[K] W_flag 0,
      (∀ v : N_flag 0, I (R v) = v) ∧
      (∀ (k : Fin (m + 1)) (v : N_flag 0), (v : V) ∈ N_flag k → (R v : W) ∈ W_flag k)) ↔
      ∀ k : Fin (m + 1), N_flag k ≤ (W_flag k).map I :=
  ⟨fun ⟨R, hinv, hmem⟩ ↦ le_map_of_exists_rightInverse_filtered I W_flag N_flag hN R hinv hmem,
    fun hle ↦ exists_rightInverse_filtered_of_le_map I W_flag N_flag hW hN hle⟩

/-- Ambient-space version of `LinearMap.exists_rightInverse_filtered`: when `W_flag 0 = ⊤` and
`N_flag 0 = ⊤`, there exists `R : V →ₗ[K] W` such that `I.comp R = LinearMap.id` and
`(N_flag k).map R ≤ W_flag k` for every `k : Fin (m + 1)`. -/
theorem exists_rightInverse_filtered_top (I : W →ₗ[K] V) {m : ℕ}
    (W_flag : Fin (m + 1) → Submodule K W) (N_flag : Fin (m + 1) → Submodule K V)
    (hW : Antitone W_flag) (hN : Antitone N_flag)
    (hmap : ∀ k : Fin (m + 1), (W_flag k).map I = N_flag k)
    (hW0 : W_flag 0 = ⊤) (hN0 : N_flag 0 = ⊤) :
    ∃ R : V →ₗ[K] W,
      I.comp R = LinearMap.id ∧ ∀ k : Fin (m + 1), (N_flag k).map R ≤ W_flag k := by
  obtain ⟨R₀, hR₀_inv, hR₀_mem⟩ := exists_rightInverse_filtered I W_flag N_flag hW hN hmap
  let eW : W_flag 0 ≃ₗ[K] W := LinearEquiv.ofTop (W_flag 0) hW0
  let eN : N_flag 0 ≃ₗ[K] V := LinearEquiv.ofTop (N_flag 0) hN0
  refine ⟨eW.toLinearMap ∘ₗ R₀ ∘ₗ eN.symm.toLinearMap, LinearMap.ext fun v ↦ ?_, ?_⟩
  · simpa [eW, eN] using hR₀_inv (eN.symm v)
  · rintro k - ⟨v, hv, rfl⟩
    exact hR₀_mem k (eN.symm v) hv

/-- Ambient-space filtered right inverse assuming `N_flag 0 = ⊤` and the sharp inclusion condition
`∀ k, N_flag k ≤ (W_flag k).map I`. -/
theorem exists_rightInverse_filtered_of_eq_top (I : W →ₗ[K] V) {m : ℕ}
    (W_flag : Fin (m + 1) → Submodule K W) (N_flag : Fin (m + 1) → Submodule K V)
    (hW : Antitone W_flag) (hN : Antitone N_flag)
    (hle : ∀ k : Fin (m + 1), N_flag k ≤ (W_flag k).map I)
    (hN0 : N_flag 0 = ⊤) :
    ∃ R : V →ₗ[K] W,
      I.comp R = LinearMap.id ∧ ∀ k : Fin (m + 1), (N_flag k).map R ≤ W_flag k := by
  obtain ⟨R₀, hR₀_inv, hR₀_mem⟩ := exists_rightInverse_filtered_of_le_map I W_flag N_flag hW hN hle
  let eN : N_flag 0 ≃ₗ[K] V := LinearEquiv.ofTop (N_flag 0) hN0
  refine ⟨(W_flag 0).subtype ∘ₗ R₀ ∘ₗ eN.symm.toLinearMap, LinearMap.ext fun v ↦ ?_, ?_⟩
  · simpa [eN] using hR₀_inv (eN.symm v)
  · rintro k - ⟨v, hv, rfl⟩
    exact hR₀_mem k (eN.symm v) hv

/-- When `N_flag 0 = ⊤`, an ambient-space filtered right inverse `R : V →ₗ[K] W` exists if and
only if `N_flag k ≤ (W_flag k).map I` for every `k : Fin (m + 1)`. -/
theorem exists_rightInverse_filtered_top_iff (I : W →ₗ[K] V) {m : ℕ}
    (W_flag : Fin (m + 1) → Submodule K W) (N_flag : Fin (m + 1) → Submodule K V)
    (hW : Antitone W_flag) (hN : Antitone N_flag) (hN0 : N_flag 0 = ⊤) :
    (∃ R : V →ₗ[K] W,
      I.comp R = LinearMap.id ∧ ∀ k : Fin (m + 1), (N_flag k).map R ≤ W_flag k) ↔
      ∀ k : Fin (m + 1), N_flag k ≤ (W_flag k).map I :=
  ⟨fun ⟨R, hinv, hmem⟩ ↦ le_map_of_rightInverse_of_map_le I W_flag N_flag R hinv hmem,
    fun hle ↦ exists_rightInverse_filtered_of_eq_top I W_flag N_flag hW hN hle hN0⟩

end DivisionRingFiltered

section Witnesses

private def projFinThreeToTwo : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun w i := w i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def liftFinTwoToThree : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v j := if j.1 = 0 then v 0 else if j.1 = 1 then v 1 else v 0
  map_add' u v := by
    ext j
    rcases j with ⟨_ | _ | _ | _, hj⟩ <;> simp
  map_smul' c v := by
    ext j
    rcases j with ⟨_ | _ | _ | _, hj⟩ <;> simp

private def diagLineThree : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {w | w 0 = w 1 ∧ w 2 = w 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨congrArg₂ (· + ·) ha.1 hb.1, congrArg₂ (· + ·) ha.2 hb.2⟩
  smul_mem' c _ ha := ⟨congrArg (c * ·) ha.1, congrArg (c * ·) ha.2⟩

private def diagLineTwo : Submodule ℝ (Fin 2 → ℝ) where
  carrier := {v | v 0 = v 1}
  zero_mem' := rfl
  add_mem' ha hb := congrArg₂ (· + ·) ha hb
  smul_mem' c _ ha := congrArg (c * ·) ha

private def posWFlag : Fin 3 → Submodule ℝ (Fin 3 → ℝ)
  | ⟨0, _⟩ => ⊤
  | ⟨1, _⟩ => diagLineThree
  | ⟨_ + 2, _⟩ => ⊥

private def posNFlag : Fin 3 → Submodule ℝ (Fin 2 → ℝ)
  | ⟨0, _⟩ => ⊤
  | ⟨1, _⟩ => diagLineTwo
  | ⟨_ + 2, _⟩ => ⊥

private def negWFlag : Fin 2 → Submodule ℝ (Fin 3 → ℝ)
  | ⟨0, _⟩ => ⊤
  | ⟨_ + 1, _⟩ => LinearMap.ker projFinThreeToTwo

private def negNFlag : Fin 2 → Submodule ℝ (Fin 2 → ℝ)
  | ⟨0, _⟩ => ⊤
  | ⟨_ + 1, _⟩ => diagLineTwo

private lemma antitone_posWFlag : Antitone posWFlag := by
  intro i j hij
  rw [Fin.le_def] at hij
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _, hj⟩ <;>
    dsimp at hij <;>
    first | exact le_rfl | exact le_top | exact bot_le | omega

private lemma antitone_posNFlag : Antitone posNFlag := by
  intro i j hij
  rw [Fin.le_def] at hij
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _, hj⟩ <;>
    dsimp at hij <;>
    first | exact le_rfl | exact le_top | exact bot_le | omega

private lemma diagLineThree_ne_bot : diagLineThree ≠ ⊥ := by
  intro hbot
  have hmem : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ diagLineThree := ⟨rfl, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem 0)

private lemma diagLineThree_ne_top : diagLineThree ≠ ⊤ := by
  intro htop
  have hmem : (fun j : Fin 3 ↦ if j.1 = 0 then (1 : ℝ) else 0) ∈ diagLineThree :=
    htop.symm ▸ Submodule.mem_top
  exact one_ne_zero hmem.1

private lemma diagLineTwo_ne_bot : diagLineTwo ≠ ⊥ := by
  intro hbot
  have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ diagLineTwo := rfl
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem 0)

private lemma diagLineTwo_ne_top : diagLineTwo ≠ ⊤ := by
  intro htop
  have hmem : (fun i : Fin 2 ↦ if i.1 = 0 then (1 : ℝ) else 0) ∈ diagLineTwo :=
    htop.symm ▸ Submodule.mem_top
  exact one_ne_zero hmem

private lemma projFinThreeToTwo_comp_lift :
    projFinThreeToTwo.comp liftFinTwoToThree = LinearMap.id := by
  ext v i
  rcases i with ⟨_ | _ | _, hi⟩ <;> simp [projFinThreeToTwo, liftFinTwoToThree]
  omega

/-- Positive non-vacuity witness on `Fin 3 → ℝ` and `Fin 2 → ℝ`: for the coordinate projection
`I (w₀, w₁, w₂) = (w₀, w₁)` and the strictly decreasing flags
`⊤ > {(x, x, x)} > ⊥` and `⊤ > {(x, x)} > ⊥`, the image condition `(W_flag k).map I = N_flag k`
holds for every `k : Fin 3`, and the explicit linear map `R (v₀, v₁) = (v₀, v₁, v₀)` is a
filtered right inverse satisfying `I.comp R = LinearMap.id` and `(N_flag k).map R ≤ W_flag k`. -/
theorem exists_rightInverse_filtered_fin_three_fin_two_real :
    ∃ (I : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (W_flag : Fin 3 → Submodule ℝ (Fin 3 → ℝ))
      (N_flag : Fin 3 → Submodule ℝ (Fin 2 → ℝ))
      (R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      Antitone W_flag ∧ Antitone N_flag ∧
      W_flag 0 = ⊤ ∧ N_flag 0 = ⊤ ∧
      W_flag 1 ≠ ⊥ ∧ W_flag 1 ≠ ⊤ ∧
      N_flag 1 ≠ ⊥ ∧ N_flag 1 ≠ ⊤ ∧
      (∀ k : Fin 3, (W_flag k).map I = N_flag k) ∧
      I.comp R = LinearMap.id ∧
      (∀ k : Fin 3, (N_flag k).map R ≤ W_flag k) ∧
      (∀ v : Fin 2 → ℝ, R v 0 = v 0 ∧ R v 1 = v 1 ∧ R v 2 = v 0) := by
  refine ⟨projFinThreeToTwo, posWFlag, posNFlag, liftFinTwoToThree,
    antitone_posWFlag, antitone_posNFlag, rfl, rfl,
    diagLineThree_ne_bot, diagLineThree_ne_top, diagLineTwo_ne_bot, diagLineTwo_ne_top,
    ?_, projFinThreeToTwo_comp_lift, ?_, fun v ↦ by simp [liftFinTwoToThree]⟩
  · intro k
    rcases k with ⟨_ | _ | _ | _, hk⟩
    · apply le_antisymm le_top
      intro v _
      exact ⟨liftFinTwoToThree v, Submodule.mem_top,
        DFunLike.congr_fun projFinThreeToTwo_comp_lift v⟩
    · apply le_antisymm
      · rintro _ ⟨w, hw, rfl⟩
        exact hw.1
      · intro v hv
        have hv' : v 0 = v 1 := hv
        refine ⟨liftFinTwoToThree v, ⟨?_, ?_⟩, DFunLike.congr_fun projFinThreeToTwo_comp_lift v⟩
        · simpa [liftFinTwoToThree] using hv'
        · simp [liftFinTwoToThree]
    · simp [posWFlag, posNFlag]
    · omega
  · intro k
    rcases k with ⟨_ | _ | _ | _, hk⟩
    · exact le_top
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v 0 = v 1 := hv
      refine ⟨?_, ?_⟩
      · simpa [liftFinTwoToThree] using hv'
      · simp [liftFinTwoToThree]
    · simp [posWFlag, posNFlag]
    · omega

/-- Negative sharpness witness on `Fin 3 → ℝ` and `Fin 2 → ℝ`: for the coordinate projection
`I (w₀, w₁, w₂) = (w₀, w₁)`, `W_flag 0 = ⊤ ≥ W_flag 1 = ker I`, and
`N_flag 0 = ⊤ ≥ N_flag 1 = {(x, x)}`, all compatibility assumptions hold at level `0` and both
level-`1` subspaces are nontrivial proper subspaces, yet `N_flag 1 ≰ (W_flag 1).map I` (so
`(W_flag 1).map I ≠ N_flag 1`) and no filtered right inverse exists in either the restricted or
ambient formulation. -/
theorem exists_not_rightInverse_filtered_fin_three_fin_two_real :
    ∃ (I : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (W_flag : Fin 2 → Submodule ℝ (Fin 3 → ℝ))
      (N_flag : Fin 2 → Submodule ℝ (Fin 2 → ℝ)),
      Antitone W_flag ∧ Antitone N_flag ∧
      W_flag 0 = ⊤ ∧ N_flag 0 = ⊤ ∧
      W_flag 1 ≠ ⊥ ∧ N_flag 1 ≠ ⊥ ∧ N_flag 1 ≠ ⊤ ∧
      (W_flag 0).map I = N_flag 0 ∧
      ¬ (N_flag 1 ≤ (W_flag 1).map I) ∧
      (W_flag 1).map I ≠ N_flag 1 ∧
      ¬ (∃ R : N_flag 0 →ₗ[ℝ] W_flag 0,
          (∀ v : N_flag 0, I (R v) = v) ∧
          (∀ (k : Fin 2) (v : N_flag 0), (v : Fin 2 → ℝ) ∈ N_flag k →
            (R v : Fin 3 → ℝ) ∈ W_flag k)) ∧
      ¬ (∃ R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
          I.comp R = LinearMap.id ∧ ∀ k : Fin 2, (N_flag k).map R ≤ W_flag k) := by
  have hW : Antitone negWFlag := by
    intro i j hij
    rw [Fin.le_def] at hij
    rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩ <;>
      dsimp at hij <;>
      first | exact le_rfl | exact le_top | omega
  have hN : Antitone negNFlag := by
    intro i j hij
    rw [Fin.le_def] at hij
    rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩ <;>
      dsimp at hij <;>
      first | exact le_rfl | exact le_top | omega
  have hW1_ne_bot : negWFlag 1 ≠ ⊥ := by
    intro hbot
    have hker : (fun j : Fin 3 ↦ if j.1 = 2 then (1 : ℝ) else 0) ∈ negWFlag 1 := by
      ext i
      rcases i with ⟨_ | _ | _, hi⟩ <;> simp [projFinThreeToTwo]
      omega
    rw [hbot, Submodule.mem_bot] at hker
    exact one_ne_zero (α := ℝ) (by simpa using congrFun hker (2 : Fin 3))
  have hmap0 : (negWFlag 0).map projFinThreeToTwo = negNFlag 0 := by
    apply le_antisymm le_top
    intro v _
    exact ⟨liftFinTwoToThree v, Submodule.mem_top,
      DFunLike.congr_fun projFinThreeToTwo_comp_lift v⟩
  have hnot_le : ¬ (negNFlag 1 ≤ (negWFlag 1).map projFinThreeToTwo) := by
    intro hle
    have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ (negWFlag 1).map projFinThreeToTwo :=
      hle (show (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ diagLineTwo from rfl)
    obtain ⟨w, hw, hIw⟩ := hmem
    dsimp [negWFlag] at hw
    have h0 : projFinThreeToTwo w 0 = 0 := congrFun (LinearMap.mem_ker.mp hw) 0
    have h1 : projFinThreeToTwo w 0 = 1 := congrFun hIw 0
    exact zero_ne_one (h0.symm.trans h1)
  refine ⟨projFinThreeToTwo, negWFlag, negNFlag, hW, hN, rfl, rfl, hW1_ne_bot,
    diagLineTwo_ne_bot, diagLineTwo_ne_top, hmap0, hnot_le, ?_, ?_, ?_⟩
  · intro heq
    exact hnot_le (heq ▸ le_rfl)
  · rintro ⟨R, hinv, hmem⟩
    exact hnot_le (le_map_of_exists_rightInverse_filtered
      projFinThreeToTwo negWFlag negNFlag hN R hinv hmem 1)
  · rintro ⟨R, hinv, hmem⟩
    exact hnot_le (le_map_of_rightInverse_of_map_le
      projFinThreeToTwo negWFlag negNFlag R hinv hmem 1)

end Witnesses

end LinearMap
