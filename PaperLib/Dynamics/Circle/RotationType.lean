module

public import PaperLib.Dynamics.Circle.PiecewiseSmooth
public import PaperLib.Dynamics.Teichmuller.IntervalExchange.Boundary
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Rotation-Type Permutation Pairs, Singularity Orbits, and Stable Subspaces

Combinatorial and symplectic geometry of rotation-shift permutation pairs
(`Dynamics.IsRotationShiftPermPair`), explicit $3$-cycle formula for the canonical singularity
permutation (`Dynamics.ietSingularityPerm`), the real intersection operator
(`Dynamics.ietIntersectionLin`), stable subspaces (`Dynamics.rotationStableSubspace`), and
log-slope jump-ratio adjustment (`Dynamics.logSlopeJumpRatio`).

## Main declarations

- `Dynamics.IsRotationShiftPermPair`, `Dynamics.rotationTypePermPair`,
  `Dynamics.isRotationShiftPermPair_rotationTypePermPair`,
  `Dynamics.isIrreduciblePermPair_of_rotationShift`: rotation-shift permutation pairs on `d ≥ 2`
  letters with shift parameter $k$ ($k + 2 \le d$) and their irreducibility.
- `Dynamics.ietSingularityPerm_of_rotationShift`,
  `Dynamics.sameCycle_ietSingularityPerm_iff_of_rotationShift`,
  `Dynamics.natCard_quotient_sameCycle_ietSingularityPerm_of_rotationShift`: explicit $3$-cycle
  formula and $d - 1$ orbit count for `Dynamics.ietSingularityPerm`.
- `Dynamics.ietIntersectionLin`,
  `Dynamics.ietIntersectionLin_apply_of_rotationShift`,
  `Dynamics.mem_ker_ietIntersectionLin_iff_of_rotationShift`,
  `Dynamics.finrank_ker_ietIntersectionLin_of_rotationShift`: $(d - 2)$-dimensional kernel of
  $\Omega^\pi_{\mathbb{R}}$.
- `Dynamics.rotationKernelOrth`, `Dynamics.mem_rotationKernelOrth_iff_of_rotationShift`,
  `Dynamics.mem_rotationKernelOrth_iff_forall_ietSingularityVec`,
  `Dynamics.rotationStableSubspace`, `Dynamics.rotationStableRatio`,
  `Dynamics.mem_rotationStableSubspace_iff_of_rotationShift`,
  `Dynamics.finrank_rotationStableSubspace_of_rotationShift`: $1$-dimensional stable space
  $E^s(\lambda, \pi) = \lambda^\perp \cap (\ker\Omega^\pi_{\mathbb{R}})^\perp$.
- `Dynamics.logSlopeJumpRatio`, `Dynamics.circleJumpRatio_plCircleLift_eq_logSlopeJumpRatio`,
  `Dynamics.existsUnique_mem_rotationStableSubspace_logSlopeJumpRatio_eq_one`,
  `Dynamics.logSlopeJumpRatio_add_of_mem_rotationShift`: unique stable-space adjustment removing
  the artificial break at $j_0 = d - k - 1$ while preserving interior jump ratios.
-/

namespace Dynamics

open scoped Matrix

section RotationShiftPermPair

variable {𝒜 : Type*} [Fintype 𝒜]

/-- A permutation pair $\pi = (\pi_t, \pi_b)$ on a finite alphabet $\mathcal{A}$ of cardinality
$d \ge 2$ is of *rotation-shift type* with parameter $k$ ($0 \le k \le d - 2$) if
$(\pi_b(\pi_t^{-1}(i)) : \mathbb{N}) = (i + k + 1) \bmod d$ for all $i \in \mathrm{Fin}\, d$. -/
@[expose] public def IsRotationShiftPermPair (π : PermPair 𝒜) (k : ℕ) : Prop :=
  2 ≤ Fintype.card 𝒜 ∧ k + 2 ≤ Fintype.card 𝒜 ∧
    ∀ i : Fin (Fintype.card 𝒜), (π.bot (π.top.symm i) : ℕ) = (i.1 + k + 1) % Fintype.card 𝒜

/-- Definitional equality for `Dynamics.IsRotationShiftPermPair`. -/
public lemma isRotationShiftPermPair_def (π : PermPair 𝒜) (k : ℕ) :
    IsRotationShiftPermPair π k = (2 ≤ Fintype.card 𝒜 ∧ k + 2 ≤ Fintype.card 𝒜 ∧
      ∀ i : Fin (Fintype.card 𝒜),
        (π.bot (π.top.symm i) : ℕ) = (i.1 + k + 1) % Fintype.card 𝒜) := rfl

/-- Characterization of `Dynamics.IsRotationShiftPermPair`. -/
public lemma isRotationShiftPermPair_iff (π : PermPair 𝒜) (k : ℕ) :
    IsRotationShiftPermPair π k ↔ 2 ≤ Fintype.card 𝒜 ∧ k + 2 ≤ Fintype.card 𝒜 ∧
      ∀ i : Fin (Fintype.card 𝒜),
        (π.bot (π.top.symm i) : ℕ) = (i.1 + k + 1) % Fintype.card 𝒜 := Iff.rfl

/-- Canonical rotation-type permutation pair on `Fin d` with shift parameter $k$ ($k + 2 \le d$). -/
@[expose] public def rotationTypePermPair (d k : ℕ) (hk : k + 2 ≤ d) : PermPair (Fin d) where
  top := finCongr (Fintype.card_fin d).symm
  bot :=
    { toFun := fun i ↦ ⟨(i.1 + k + 1) % d, by rw [Fintype.card_fin]; exact Nat.mod_lt _ (by omega)⟩
      invFun := fun j ↦ ⟨(j.1 + (d - (k + 1))) % d, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only; rw [Nat.mod_add_mod, show i.1 + k + 1 + (d - (k + 1)) = i.1 + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun j ↦ Fin.ext (by
        have hjlt : j.1 < d := by simpa [Fintype.card_fin] using j.isLt
        dsimp only; rw [Nat.add_assoc _ k 1, Nat.mod_add_mod,
          show j.1 + (d - (k + 1)) + (k + 1) = j.1 + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]) }

/-- `rotationTypePermPair d k hk` satisfies `IsRotationShiftPermPair _ k`. -/
public theorem isRotationShiftPermPair_rotationTypePermPair (d k : ℕ) (hk : k + 2 ≤ d) :
    IsRotationShiftPermPair (rotationTypePermPair d k hk) k :=
  ⟨by simp [Fintype.card_fin]; omega, by simpa [Fintype.card_fin] using hk,
    fun i ↦ by simp [rotationTypePermPair, Fintype.card_fin]⟩

/-- Every rotation-shift permutation pair is irreducible. -/
public theorem isIrreduciblePermPair_of_rotationShift {π : PermPair 𝒜} {k : ℕ}
    (hπ : IsRotationShiftPermPair π k) : IsIrreduciblePermPair π := by
  rcases hπ with ⟨hd2, hkd, hmod⟩; set d := Fintype.card 𝒜; rw [isIrreduciblePermPair_iff]
  intro r hr1 hrd heq; let m₀ : ℕ := d - k - 1
  let α₀ : 𝒜 := π.top.symm ⟨m₀, by omega⟩; let α₁ : 𝒜 := π.top.symm ⟨m₀ - 1, by omega⟩
  have hbot₀ : (π.bot α₀ : ℕ) = 0 := by
    dsimp only [α₀]; rw [hmod ⟨m₀, by omega⟩]
    change (m₀ + k + 1) % d = 0; rw [show m₀ + k + 1 = d by omega, Nat.mod_self]
  have hbot₁ : (π.bot α₁ : ℕ) = d - 1 := by
    dsimp only [α₁]; rw [hmod ⟨m₀ - 1, by omega⟩]
    change (m₀ - 1 + k + 1) % d = d - 1
    rw [show m₀ - 1 + k + 1 = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hmem₀ : α₀ ∈ {α | (π.bot α : ℕ) < r} := by simp only [Set.mem_ofPred_eq, hbot₀]; exact hr1
  rw [← heq] at hmem₀
  have hmem₁ : α₁ ∈ {α | (π.top α : ℕ) < r} := by
    simp only [Set.mem_ofPred_eq, α₁, Equiv.apply_symm_apply, Fin.val_mk]
    have : m₀ < r := by simpa [α₀] using hmem₀
    omega
  rw [heq] at hmem₁; simp only [Set.mem_ofPred_eq, hbot₁] at hmem₁; omega

/-- Explicit formula for `ietSingularityPerm π` in the rotation-shift case:
$\sigma(0) = d - k - 1$, $\sigma(d - k - 1) = d$, $\sigma(d) = 0$, and $\sigma(j) = j$
otherwise. -/
public theorem ietSingularityPerm_of_rotationShift [Nonempty 𝒜] {π : PermPair 𝒜}
    {k : ℕ} (hπ : IsRotationShiftPermPair π k) (j : Fin (Fintype.card 𝒜 + 1)) :
    ietSingularityPerm π j =
      if j = 0 then ⟨Fintype.card 𝒜 - k - 1, by have := hπ.2.1; omega⟩
      else if j.1 = Fintype.card 𝒜 - k - 1 then Fin.last (Fintype.card 𝒜)
      else if j = Fin.last (Fintype.card 𝒜) then 0
      else j := by
  have hd2 := hπ.1; have hkd := hπ.2.1; have hmod := hπ.2.2
  have hpi : ∀ i : Fin (Fintype.card 𝒜), (ietMonodromy π i : ℕ) =
      (i.1 + k + 1) % Fintype.card 𝒜 := fun i ↦ hmod i
  have hsymm : ∀ m : Fin (Fintype.card 𝒜), ((ietMonodromy π).symm m : ℕ) =
      (m.1 + (Fintype.card 𝒜 - (k + 1))) % Fintype.card 𝒜 := fun m ↦ by
    have h1 := hpi ((ietMonodromy π).symm m); rw [Equiv.apply_symm_apply] at h1
    have hlt := ((ietMonodromy π).symm m).isLt
    rw [show (m.1 + (Fintype.card 𝒜 - (k + 1))) % Fintype.card 𝒜 =
        (((ietMonodromy π).symm m : ℕ) + k + 1 + (Fintype.card 𝒜 - (k + 1))) % Fintype.card 𝒜 by
          rw [h1, Nat.mod_add_mod],
      show ((ietMonodromy π).symm m : ℕ) + k + 1 + (Fintype.card 𝒜 - (k + 1)) =
        ((ietMonodromy π).symm m : ℕ) + Fintype.card 𝒜 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [ietSingularityPerm_zero]; simp only [↓reduceIte]; exact Fin.ext (by
      simpa only [Fin.val_castSucc, hsymm ⟨0, Fintype.card_pos⟩, zero_add,
        Nat.mod_eq_of_lt (by omega : Fintype.card 𝒜 - (k + 1) < Fintype.card 𝒜)] using
        (by omega : Fintype.card 𝒜 - (k + 1) = Fintype.card 𝒜 - k - 1))
  · simp only [Fin.succ_ne_zero, ↓reduceIte]
    by_cases him : i.succ.1 = Fintype.card 𝒜 - k - 1
    · have hpi_eq : (ietMonodromy π i : ℕ) = Fintype.card 𝒜 - 1 := by
        rw [hpi i, show i.1 + k + 1 = Fintype.card 𝒜 - 1 by simp at him; omega,
          Nat.mod_eq_of_lt (by omega)]
      simp only [him, ↓reduceIte]
      exact ietSingularityPerm_succ_of_last π (by omega)
    · simp only [him, ↓reduceIte]
      by_cases hil : i.succ = Fin.last (Fintype.card 𝒜)
      · have hi_eq : i.1 = Fintype.card 𝒜 - 1 := by
          have := congrArg Fin.val hil; rw [Fin.val_succ, Fin.val_last] at this; omega
        have hpi_eq : (ietMonodromy π i : ℕ) = k := by
          rw [hpi i, show i.1 + k + 1 = k + Fintype.card 𝒜 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hlt : (ietMonodromy π i : ℕ) + 1 < Fintype.card 𝒜 := by omega
        rw [ite_eq_left hil, ietSingularityPerm_succ_of_lt π hlt]
        exact Fin.ext (by
          rw [Fin.val_castSucc, Fin.val_zero, hsymm ⟨(ietMonodromy π i : ℕ) + 1, hlt⟩]
          dsimp only; rw [hpi_eq, show k + 1 + (Fintype.card 𝒜 - (k + 1)) = Fintype.card 𝒜
            by omega, Nat.mod_self])
      · have hi_lt : i.1 + 1 < Fintype.card 𝒜 := by
          have := Fin.val_ne_iff.mpr hil; rw [Fin.val_succ, Fin.val_last] at this; omega
        have hpi_ne : (ietMonodromy π i : ℕ) ≠ Fintype.card 𝒜 - 1 := by
          rw [hpi i]; simp only [Fin.val_succ] at him
          rcases lt_or_gt_of_ne him with hlt | hgt
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show i.1 + k + 1 = (i.1 + 1 - (Fintype.card 𝒜 - k)) + Fintype.card 𝒜 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hlt : (ietMonodromy π i : ℕ) + 1 < Fintype.card 𝒜 := by
          have := (ietMonodromy π i).isLt; omega
        simp only [hil, ↓reduceIte]; rw [ietSingularityPerm_succ_of_lt π hlt]
        exact Fin.ext (by
          rw [Fin.val_castSucc, hsymm ⟨(ietMonodromy π i : ℕ) + 1, hlt⟩, Fin.val_succ]
          dsimp only; rw [hpi i, Nat.add_assoc _ 1 _, Nat.mod_add_mod,
            show i.1 + k + 1 + (1 + (Fintype.card 𝒜 - (k + 1))) = i.1 + 1 + Fintype.card 𝒜
              by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt])

/-- Cycle relation of `ietSingularityPerm π` in the rotation-shift case: $\{0, d - k - 1, d\}$
forms a single $3$-cycle and every remaining index is a fixed point. -/
public theorem sameCycle_ietSingularityPerm_iff_of_rotationShift [Nonempty 𝒜]
    {π : PermPair 𝒜} {k : ℕ} (hπ : IsRotationShiftPermPair π k)
    (i j : Fin (Fintype.card 𝒜 + 1)) :
    (ietSingularityPerm π).SameCycle i j ↔ i = j ∨
      ((i = 0 ∨ i.1 = Fintype.card 𝒜 - k - 1 ∨ i = Fin.last (Fintype.card 𝒜)) ∧
        (j = 0 ∨ j.1 = Fintype.card 𝒜 - k - 1 ∨ j = Fin.last (Fintype.card 𝒜))) := by
  have hkd := hπ.2.1; let m₀ : Fin (Fintype.card 𝒜 + 1) := ⟨Fintype.card 𝒜 - k - 1, by omega⟩
  have hm0 : m₀ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [m₀] at this; omega
  have h0m : (ietSingularityPerm π).SameCycle 0 m₀ :=
    ⟨1, by rw [zpow_one, ietSingularityPerm_of_rotationShift hπ]; simp [m₀]⟩
  have h0l : (ietSingularityPerm π).SameCycle 0 (Fin.last (Fintype.card 𝒜)) :=
    h0m.trans ⟨1, by rw [zpow_one, ietSingularityPerm_of_rotationShift hπ]; simp [hm0, m₀]⟩
  have hfix : ∀ x, ¬ (x = 0 ∨ x.1 = Fintype.card 𝒜 - k - 1 ∨ x = Fin.last (Fintype.card 𝒜)) →
      ietSingularityPerm π x = x := fun x hx ↦ by
    push Not at hx; rw [ietSingularityPerm_of_rotationShift hπ]; simp [hx.1, hx.2.1, hx.2.2]
  have h0of : ∀ x, (x = 0 ∨ x.1 = Fintype.card 𝒜 - k - 1 ∨ x = Fin.last (Fintype.card 𝒜)) →
      (ietSingularityPerm π).SameCycle 0 x := by
    rintro x (rfl | hx | rfl); exacts [Equiv.Perm.SameCycle.rfl, (Fin.ext hx : x = m₀) ▸ h0m, h0l]
  constructor
  · intro hij
    by_cases hi : i = 0 ∨ i.1 = Fintype.card 𝒜 - k - 1 ∨ i = Fin.last (Fintype.card 𝒜)
    · by_cases hj : j = 0 ∨ j.1 = Fintype.card 𝒜 - k - 1 ∨ j = Fin.last (Fintype.card 𝒜)
      · exact Or.inr ⟨hi, hj⟩
      · exact absurd (hij.eq_of_right (hfix j hj) ▸ hi) hj
    · exact Or.inl (hij.eq_of_left (hfix i hi))
  · rintro (rfl | ⟨hi, hj⟩); exacts [Equiv.Perm.SameCycle.rfl, (h0of i hi).symm.trans (h0of j hj)]

/-- For a rotation-shift permutation pair on `d` letters, `ietSingularityPerm π` has `d - 1`
orbits. -/
public theorem natCard_quotient_sameCycle_ietSingularityPerm_of_rotationShift [Nonempty 𝒜]
    {π : PermPair 𝒜} {k : ℕ} (hπ : IsRotationShiftPermPair π k) :
    Nat.card (ietSingularityOrbit π) = Fintype.card 𝒜 - 1 := by
  have hkd := hπ.2.1; let m₀ : ℕ := Fintype.card 𝒜 - k - 1
  let toF : Fin (Fintype.card 𝒜 + 1) → Fin (Fintype.card 𝒜 - 1) := fun i ↦
    if i.1 = 0 ∨ i.1 = Fintype.card 𝒜 then ⟨m₀ - 1, by omega⟩
    else ⟨(i.1 - 1) % (Fintype.card 𝒜 - 1), Nat.mod_lt _ (by omega)⟩
  have htoF_tri : ∀ x : Fin (Fintype.card 𝒜 + 1),
      (x = 0 ∨ x.1 = m₀ ∨ x = Fin.last (Fintype.card 𝒜)) → toF x = ⟨m₀ - 1, by omega⟩ := by
    rintro x (rfl | hxm | rfl)
    · simp [toF]
    · dsimp only [toF]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Fin.ext_iff, Fin.val_mk, Fin.val_mk, hxm,
        Nat.mod_eq_of_lt (by omega)]
    · simp [toF]
  let qEquiv : ietSingularityOrbit π ≃ Fin (Fintype.card 𝒜 - 1) :=
    { toFun := Quotient.lift toF fun i j hij ↦ by
        change (ietSingularityPerm π).SameCycle i j at hij
        rw [sameCycle_ietSingularityPerm_iff_of_rotationShift hπ] at hij
        rcases hij with rfl | ⟨hi, hj⟩; exacts [rfl, (htoF_tri i hi).trans (htoF_tri j hj).symm]
      invFun := fun r ↦ Quotient.mk _ ⟨r.1 + 1, by have hr := r.isLt; omega⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun i ↦ Quotient.sound <| by
        change (ietSingularityPerm π).SameCycle ⟨(toF i).1 + 1, _⟩ i; dsimp only [toF]
        split_ifs with h0l
        · rw [sameCycle_ietSingularityPerm_iff_of_rotationShift hπ]
          refine Or.inr ⟨Or.inr (Or.inl (by simp; omega)), ?_⟩
          rcases h0l with h0 | hl; exacts [Or.inl (Fin.ext h0), Or.inr (Or.inr (Fin.ext hl))]
        · push Not at h0l
          have hi := i.isLt
          have hfin : (⟨(⟨(i.1 - 1) % (Fintype.card 𝒜 - 1),
              Nat.mod_lt (i.1 - 1) (by omega)⟩ : Fin (Fintype.card 𝒜 - 1)).1 + 1,
              by omega⟩ : Fin (Fintype.card 𝒜 + 1)) = i := Fin.ext (by
            dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hfin]
      right_inv := fun r ↦ by
        have hr := r.isLt
        change toF ⟨r.1 + 1, _⟩ = r; dsimp only [toF]
        rw [ite_eq_right_iff.mpr (by simp; omega)]
        exact Fin.ext (by simp [Nat.mod_eq_of_lt hr]) }
  rw [Nat.card_congr qEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Real linear operator $(\Omega^\pi_{\mathbb{R}} v) = \Omega^\pi *ᵥ v$ associated with
`Dynamics.ietIntersectionMatrix π`. -/
noncomputable def ietIntersectionLin (π : PermPair 𝒜) : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ) :=
  ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin

/-- Definitional equality for `Dynamics.ietIntersectionLin`. -/
lemma ietIntersectionLin_def (π : PermPair 𝒜) :
    ietIntersectionLin π = ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin := rfl

/-- Pointwise evaluation of `Dynamics.ietIntersectionLin`. -/
@[simp, grind =] lemma ietIntersectionLin_apply (π : PermPair 𝒜) (v : 𝒜 → ℝ) :
    ietIntersectionLin π v = (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ v := rfl

/-- Explicit block formula for `ietIntersectionLin π u` in the rotation-shift case:
$(\Omega^\pi u)_\alpha = \sum_{j \ge d - k - 1} u_{\pi_t^{-1}(j)}$ for $\pi_t(\alpha) < d - k - 1$,
and $-\sum_{j < d - k - 1} u_{\pi_t^{-1}(j)}$ for $\pi_t(\alpha) \ge d - k - 1$. -/
theorem ietIntersectionLin_apply_of_rotationShift {π : PermPair 𝒜}
    {k : ℕ} (hπ : IsRotationShiftPermPair π k) (u : 𝒜 → ℝ) (α : 𝒜) :
    ietIntersectionLin π u α =
      if (π.top α : ℕ) < Fintype.card 𝒜 - k - 1 then
        ∑ j : Fin (Fintype.card 𝒜) with Fintype.card 𝒜 - k - 1 ≤ j.1, u (π.top.symm j)
      else
        -∑ j : Fin (Fintype.card 𝒜) with j.1 < Fintype.card 𝒜 - k - 1, u (π.top.symm j) := by
  rcases hπ with ⟨hd2, hkd, hmod⟩; set d := Fintype.card 𝒜; set m₀ : ℕ := d - k - 1
  have hbot : ∀ i : Fin d, (π.bot (π.top.symm i) : ℕ) =
      if i.1 < m₀ then i.1 + k + 1 else i.1 - m₀ := fun i ↦ by
    split_ifs with hi
    · rw [hmod i, Nat.mod_eq_of_lt (by omega)]
    · rw [hmod i, show i.1 + k + 1 = (i.1 - m₀) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  rw [ietIntersectionLin_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp π.top.symm]
  simp only [Matrix.map_apply, ietIntersectionMatrix_apply, Equiv.apply_symm_apply]
  have hα : π.top.symm (π.top α) = α := π.top.symm_apply_apply α
  have hzero : ∀ j : Fin d, ((π.top α).1 < m₀ ∧ j.1 < m₀) ∨ (m₀ ≤ (π.top α).1 ∧ m₀ ≤ j.1) →
      ¬ (π.top α < j ∧ π.bot (π.top.symm j) < π.bot α) ∧
      ¬ (j < π.top α ∧ π.bot α < π.bot (π.top.symm j)) := fun j hj ↦ by
    have hlt_iff : ∀ a b : Fin d, ((a.1 < m₀ ∧ b.1 < m₀) ∨ (m₀ ≤ a.1 ∧ m₀ ≤ b.1)) →
        (a < b ↔ π.bot (π.top.symm a) < π.bot (π.top.symm b)) := fun a b hab ↦ by
      rw [Fin.lt_def, Fin.lt_def, hbot a, hbot b]; rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [ha, hb, ↓reduceIte]; omega
      · simp only [not_lt.mpr ha, not_lt.mpr hb, ↓reduceIte]; omega
    have hs1 := hlt_iff (π.top α) j hj; have hs2 := hlt_iff j (π.top α) (hj.imp And.symm And.symm)
    rw [hα] at hs1 hs2; exact ⟨fun ⟨a, b⟩ ↦ (hs1.mp a).not_gt b, fun ⟨a, b⟩ ↦ (hs2.mp a).not_gt b⟩
  split_ifs with hi₀
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : m₀ ≤ j.1
    · have h1 : π.top α < j := Fin.lt_def.mpr (hi₀.trans_le hj)
      have h2 : π.bot (π.top.symm j) < π.bot α := by
        rw [Fin.lt_def, ← hα, hbot j, hbot (π.top α)]; simp only [not_lt.mpr hj, hi₀, ↓reduceIte]
        omega
      simp [h1, not_lt.mpr h1.le, h2, hj]
    · have ⟨h1, h2⟩ := hzero j (Or.inl ⟨hi₀, Nat.lt_of_not_le hj⟩); simp [h1, h2, hj]
  · rw [← Finset.sum_neg_distrib, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi₀ge := Nat.le_of_not_lt hi₀
    by_cases hj : j.1 < m₀
    · have h1 : j < π.top α := Fin.lt_def.mpr (hj.trans_le hi₀ge)
      have h2 : π.bot α < π.bot (π.top.symm j) := by
        rw [Fin.lt_def, ← hα, hbot (π.top α), hbot j]; simp only [hi₀, hj, ↓reduceIte]; omega
      simp [h1, h2, not_lt.mpr h1.le, hj]
    · have ⟨h1, h2⟩ := hzero j (Or.inr ⟨hi₀ge, Nat.le_of_not_lt hj⟩); simp [h1, h2, hj]

/-- Kernel characterization in the rotation-shift case: $u \in \ker(\Omega^\pi_{\mathbb{R}})$ iff
the two block sums $\sum_{j < d - k - 1} u_{\pi_t^{-1}(j)}$ and
$\sum_{j \ge d - k - 1} u_{\pi_t^{-1}(j)}$ both vanish. -/
theorem mem_ker_ietIntersectionLin_iff_of_rotationShift {π : PermPair 𝒜}
    {k : ℕ} (hπ : IsRotationShiftPermPair π k) (u : 𝒜 → ℝ) :
    u ∈ LinearMap.ker (ietIntersectionLin π) ↔
      (∑ j : Fin (Fintype.card 𝒜) with j.1 < Fintype.card 𝒜 - k - 1, u (π.top.symm j)) = 0 ∧
      (∑ j : Fin (Fintype.card 𝒜) with Fintype.card 𝒜 - k - 1 ≤ j.1, u (π.top.symm j)) = 0 := by
  have hkd := hπ.2.1; set d := Fintype.card 𝒜
  constructor
  · intro hu
    have h0 := congrFun hu (π.top.symm ⟨0, by omega⟩)
    have h1 := congrFun hu (π.top.symm ⟨d - k - 1, by omega⟩)
    rw [Pi.zero_apply, ietIntersectionLin_apply_of_rotationShift hπ] at h0 h1
    dsimp only [d] at h0 h1
    simp only [Equiv.apply_symm_apply, show 0 < Fintype.card 𝒜 - k - 1 by omega,
      lt_irrefl (Fintype.card 𝒜 - k - 1), ↓reduceIte, neg_eq_zero] at h0 h1
    exact ⟨h1, h0⟩
  · rintro ⟨hs1, hs2⟩; ext α
    rw [Pi.zero_apply, ietIntersectionLin_apply_of_rotationShift hπ, hs1, hs2]
    split_ifs <;> simp

/-- In the rotation-shift case on `d` letters ($d \ge 2$), $\dim \ker(\Omega^\pi_{\mathbb{R}}) =
d - 2$. -/
theorem finrank_ker_ietIntersectionLin_of_rotationShift {π : PermPair 𝒜}
    {k : ℕ} (hπ : IsRotationShiftPermPair π k) :
    Module.finrank ℝ (LinearMap.ker (ietIntersectionLin π)) = Fintype.card 𝒜 - 2 := by
  classical
  have hkd := hπ.2.1; set d := Fintype.card 𝒜; set m₀ : ℕ := d - k - 1
  have hm₀1 : 0 < m₀ := by omega
  have hm₀d : m₀ < d := by omega
  let e : LinearMap.range (ietIntersectionLin π) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w ↦ ![w.1 (π.top.symm ⟨0, by omega⟩), w.1 (π.top.symm ⟨m₀, hm₀d⟩)]
      invFun := fun p ↦ ⟨fun α ↦ if (π.top α : ℕ) < m₀ then p 0 else p 1, by
        refine ⟨fun α ↦ if (π.top α : ℕ) = 0 then -(p 1)
            else if (π.top α : ℕ) = m₀ then p 0 else 0, ?_⟩
        ext α; rw [ietIntersectionLin_apply_of_rotationShift hπ]
        have hs1 : ∑ j : Fin d with j.1 < m₀,
            (if (π.top (π.top.symm j) : ℕ) = 0 then -(p 1)
              else if (π.top (π.top.symm j) : ℕ) = m₀ then p 0 else 0) = -(p 1) := by
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
          · simp
          · intro j hj hne
            simp [show j.1 ≠ 0 from fun h ↦ hne (Fin.ext h), (Finset.mem_filter.mp hj).2.ne]
          · intro hm
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin d), hm₀1⟩) hm
        have hs2 : ∑ j : Fin d with m₀ ≤ j.1,
            (if (π.top (π.top.symm j) : ℕ) = 0 then -(p 1)
              else if (π.top (π.top.symm j) : ℕ) = m₀ then p 0 else 0) = p 0 := by
          rw [Finset.sum_eq_single (⟨m₀, hm₀d⟩ : Fin d)]
          · simp [hm₀1.ne']
          · intro j hj hne; have := (Finset.mem_filter.mp hj).2
            simp [show j.1 ≠ 0 by omega, show j.1 ≠ m₀ from fun h ↦ hne (Fin.ext h)]
          · intro hm
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨m₀, hm₀d⟩ : Fin d), le_rfl⟩) hm
        change (if (π.top α : ℕ) < m₀ then _ else _) = if (π.top α : ℕ) < m₀ then p 0 else p 1
        rw [hs1, hs2, neg_neg]⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun w ↦ by
        rcases w with ⟨_, u, rfl⟩; apply Subtype.ext; ext α
        change (if (π.top α : ℕ) < m₀ then ietIntersectionLin π u (π.top.symm ⟨0, by omega⟩)
          else ietIntersectionLin π u (π.top.symm ⟨m₀, hm₀d⟩)) = ietIntersectionLin π u α
        simp only [ietIntersectionLin_apply_of_rotationShift hπ, Equiv.apply_symm_apply]
        dsimp only [m₀, d]
        simp only [show 0 < Fintype.card 𝒜 - k - 1 by omega,
          lt_irrefl (Fintype.card 𝒜 - k - 1), ↓reduceIte]
      right_inv := fun p ↦ by ext i; fin_cases i; exacts [by simp [hm₀1], by simp] }
  have hrn := (ietIntersectionLin π).finrank_range_add_finrank_ker
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hrn
  exact Nat.eq_sub_of_add_eq' hrn

/-- Orthogonal complement $(\ker \Omega^\pi_{\mathbb{R}})^\perp \le \mathbb{R}^{\mathcal{A}}$. -/
noncomputable def rotationKernelOrth (π : PermPair 𝒜) : Submodule ℝ (𝒜 → ℝ) where
  carrier := {v : 𝒜 → ℝ | ∀ u ∈ LinearMap.ker (ietIntersectionLin π), dotProduct v u = 0}
  zero_mem' := fun u _ ↦ zero_dotProduct u
  add_mem' := fun hv hw u hu ↦ by rw [add_dotProduct, hv u hu, hw u hu, add_zero]
  smul_mem' := fun c v hv u hu ↦ by rw [smul_dotProduct, hv u hu, smul_eq_mul, mul_zero]

/-- Membership characterization for `Dynamics.rotationKernelOrth`. -/
@[simp, grind =] lemma mem_rotationKernelOrth_iff (π : PermPair 𝒜) (v : 𝒜 → ℝ) :
    v ∈ rotationKernelOrth π ↔
      ∀ u ∈ LinearMap.ker (ietIntersectionLin π), dotProduct v u = 0 := Iff.rfl

/-- Block-constancy characterization of $(\ker \Omega^\pi_{\mathbb{R}})^\perp$ in the
rotation-shift case: $v \in (\ker \Omega^\pi_{\mathbb{R}})^\perp$ iff $v_{\pi_t^{-1}(i)}$ is
constant on $\{i < d - k - 1\}$ and constant on $\{i \ge d - k - 1\}$. -/
theorem mem_rotationKernelOrth_iff_of_rotationShift {π : PermPair 𝒜}
    {k : ℕ} (hπ : IsRotationShiftPermPair π k) (v : 𝒜 → ℝ) :
    v ∈ rotationKernelOrth π ↔
      (∀ i j : Fin (Fintype.card 𝒜), i.1 < Fintype.card 𝒜 - k - 1 →
        j.1 < Fintype.card 𝒜 - k - 1 → v (π.top.symm i) = v (π.top.symm j)) ∧
      (∀ i j : Fin (Fintype.card 𝒜), Fintype.card 𝒜 - k - 1 ≤ i.1 →
        Fintype.card 𝒜 - k - 1 ≤ j.1 → v (π.top.symm i) = v (π.top.symm j)) := by
  classical
  have hkd := hπ.2.1; set d := Fintype.card 𝒜; set m₀ : ℕ := d - k - 1
  constructor
  · intro hv
    have hdiff : ∀ i j : Fin d, (i.1 < m₀ ∧ j.1 < m₀) ∨ (m₀ ≤ i.1 ∧ m₀ ≤ j.1) →
        v (π.top.symm i) = v (π.top.symm j) := fun i j hij ↦ by
      by_cases heq : i = j; · rw [heq]
      let u : 𝒜 → ℝ := fun α ↦ if α = π.top.symm i then 1 else if α = π.top.symm j then -1 else 0
      have hu_ker : u ∈ LinearMap.ker (ietIntersectionLin π) := by
        rw [mem_ker_ietIntersectionLin_iff_of_rotationShift hπ]
        have hpair : ∀ {p : Fin d → Prop} [DecidablePred p], (p i ↔ p j) →
            ∑ r : Fin d with p r, u (π.top.symm r) = 0 := fun {p} _ hpij ↦ by
          by_cases hpi : p i
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩),
              Finset.sum_eq_single j]
            · simp [u, Ne.symm heq]
            · intro r hr hrj; simp [u, (Finset.mem_erase.mp hr).1, hrj]
            · intro hnj; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm heq,
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpij.mp hpi⟩⟩) hnj
          · exact Finset.sum_eq_zero fun r hr ↦ by
              have hrp := (Finset.mem_filter.mp hr).2
              simp [u, show r ≠ i from fun h ↦ hpi (h ▸ hrp),
                show r ≠ j from fun h ↦ hpi (hpij.mpr (h ▸ hrp))]
        rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact ⟨hpair ⟨fun _ ↦ hj, fun _ ↦ hi⟩, hpair ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩
        · exact ⟨hpair ⟨fun h ↦ by omega, fun h ↦ by omega⟩, hpair ⟨fun _ ↦ hj, fun _ ↦ hi⟩⟩
      have hdot := hv u hu_ker
      rw [dotProduct, ← Equiv.sum_comp π.top.symm,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_eq_single j] at hdot
      · simp only [u, ↓reduceIte, mul_one, π.top.symm.injective.ne (Ne.symm heq),
          mul_neg] at hdot; linarith
      · intro r hr hrj; simp [u, (Finset.mem_erase.mp hr).1, hrj]
      · intro hnj; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ j⟩) hnj
    exact ⟨fun i j hi hj ↦ hdiff i j (Or.inl ⟨hi, hj⟩),
      fun i j hi hj ↦ hdiff i j (Or.inr ⟨hi, hj⟩)⟩
  · rintro ⟨hc1, hc2⟩ u hu; rw [mem_ker_ietIntersectionLin_iff_of_rotationShift hπ] at hu
    rw [dotProduct, ← Equiv.sum_comp π.top.symm,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.1 < m₀),
      show Finset.univ.filter (fun j : Fin d ↦ ¬ j.1 < m₀) =
        Finset.univ.filter (fun j : Fin d ↦ m₀ ≤ j.1) from by ext j; simp [not_lt]]
    have hs1 : ∑ j : Fin d with j.1 < m₀, v (π.top.symm j) * u (π.top.symm j) = 0 := by
      rw [Finset.sum_congr rfl fun j hj ↦
        by rw [hc1 j ⟨0, by omega⟩ (Finset.mem_filter.mp hj).2 (by dsimp; omega)],
        ← Finset.mul_sum, hu.1, mul_zero]
    have hs2 : ∑ j : Fin d with m₀ ≤ j.1, v (π.top.symm j) * u (π.top.symm j) = 0 := by
      rw [Finset.sum_congr rfl fun j hj ↦
        by rw [hc2 j ⟨m₀, by omega⟩ (Finset.mem_filter.mp hj).2 le_rfl],
        ← Finset.mul_sum, hu.2, mul_zero]
    rw [hs1, hs2, add_zero]

/-- Bridge between `rotationKernelOrth π` and vanishing inner product with `ietSingularityVec`
on the $d - 2$ fixed-point orbits $\{m\}$ ($0 < m < d$, $m \neq d - k - 1$). -/
theorem mem_rotationKernelOrth_iff_forall_ietSingularityVec
    {π : PermPair 𝒜} {k : ℕ} (hπ : IsRotationShiftPermPair π k) (v : 𝒜 → ℝ) :
    v ∈ rotationKernelOrth π ↔
      ∀ m : Fin (Fintype.card 𝒜 + 1),
        0 < m.1 → m.1 < Fintype.card 𝒜 → m.1 ≠ Fintype.card 𝒜 - k - 1 →
        dotProduct v (ietSingularityVec π ({m} : Set (Fin (Fintype.card 𝒜 + 1)))) = 0 := by
  classical
  have hkd := hπ.2.1; set d := Fintype.card 𝒜; set m₀ : ℕ := d - k - 1
  have hm₀d : m₀ ≤ d := by omega
  have hdot_m : ∀ m : Fin (d + 1), 0 < m.1 → (hmd : m.1 < d) →
      dotProduct v (ietSingularityVec π ({m} : Set (Fin (d + 1)))) =
        v (π.top.symm ⟨m.1, hmd⟩) -
          v (π.top.symm ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmd⟩) := fun m hm0 hmd ↦ by
    let i₁ : Fin d := ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmd⟩
    let i₂ : Fin d := ⟨m.1, hmd⟩
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₁, i₂] at this; omega
    rw [dotProduct, ← Equiv.sum_comp π.top.symm,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), Finset.sum_eq_single i₂]
    · have h1 : ietSingularityVec π ({m} : Set (Fin (d + 1))) (π.top.symm i₁) = -1 := by
        have hne : i₁.castSucc ≠ m := fun h ↦ by
          have := congrArg Fin.val h; simp [i₁] at this; omega
        have hs : i₁.succ = m := Fin.ext (by
          rw [Fin.val_succ]; dsimp only [i₁]; exact Nat.sub_add_cancel hm0)
        simp [ietSingularityVec_apply, hs, hne]
      have h2 : ietSingularityVec π ({m} : Set (Fin (d + 1))) (π.top.symm i₂) = 1 := by
        have hne : i₂.succ ≠ m := fun h ↦ by have := congrArg Fin.val h; simp [i₂] at this
        have hc : i₂.castSucc = m := Fin.ext rfl
        simp [ietSingularityVec_apply, hc, hne]
      rw [h1, h2]; ring
    · intro j hj hji₂
      have hne1 : j.1 ≠ m.1 - 1 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have hns : j.succ ≠ m := fun h ↦
        hne1 (by have := congrArg Fin.val h; rw [Fin.val_succ] at this; omega)
      have hnc : j.castSucc ≠ m := fun h ↦
        hji₂ (Fin.ext (by have := congrArg Fin.val h; rw [Fin.val_castSucc] at this; exact this))
      simp [ietSingularityVec_apply, hns, hnc]
    · intro hni₂; exact absurd (Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩) hni₂
  rw [mem_rotationKernelOrth_iff_of_rotationShift hπ]
  constructor
  · rintro ⟨hc1, hc2⟩ m hm0 hmd hmm₀; rw [hdot_m m hm0 hmd]
    rcases lt_or_gt_of_ne hmm₀ with hlt | hgt
    · rw [hc1 ⟨m.1, hmd⟩ ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmd⟩ hlt (by dsimp; omega),
        sub_self]
    · rw [hc2 ⟨m.1, hmd⟩ ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmd⟩ (by dsimp; omega)
        (by dsimp; omega), sub_self]
  · intro hall
    have hc0 : ∀ n : ℕ, (hn : n < m₀) →
        v (π.top.symm ⟨n, hn.trans_le hm₀d⟩) = v (π.top.symm ⟨0, by omega⟩) := fun n ↦ by
      induction n with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr; have h0 := hall ⟨r + 1, by omega⟩ (by simp) (by simp; omega) (by simp; omega)
        rw [hdot_m _ (by simp) (by simp; omega), sub_eq_zero] at h0
        simpa [ih (by omega)] using h0
    have hcm : ∀ n : ℕ, m₀ ≤ n → (hd : n < d) →
        v (π.top.symm ⟨n, hd⟩) = v (π.top.symm ⟨m₀, by omega⟩) := fun n hm hd ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      induction r with
      | zero => simp
      | succ t ih =>
        have h0 := hall ⟨t + 1 + m₀, by omega⟩ (by simp) (by simp; omega) (by dsimp only; omega)
        rw [hdot_m _ (by simp) (by simp; omega), sub_eq_zero] at h0
        simpa [ih (by omega) (by omega)] using h0
    exact ⟨fun i j hi hj ↦ (hc0 i.1 hi).trans (hc0 j.1 hj).symm,
      fun i j hi hj ↦ (hcm i.1 hi i.isLt).trans (hcm j.1 hj j.isLt).symm⟩

/-- Stable subspace $E^s(\lambda, \pi) = \lambda^\perp \cap (\ker\Omega^\pi_{\mathbb{R}})^\perp
\le \mathbb{R}^{\mathcal{A}}$. -/
noncomputable def rotationStableSubspace (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : Submodule ℝ (𝒜 → ℝ) where
  carrier := {v : 𝒜 → ℝ | dotProduct v ℓ = 0 ∧ v ∈ rotationKernelOrth π}
  zero_mem' := ⟨zero_dotProduct ℓ, (rotationKernelOrth π).zero_mem⟩
  add_mem' := fun hv hw ↦
    ⟨by rw [add_dotProduct, hv.1, hw.1, add_zero], (rotationKernelOrth π).add_mem hv.2 hw.2⟩
  smul_mem' := fun c v hv ↦
    ⟨by rw [smul_dotProduct, hv.1, smul_eq_mul, mul_zero], (rotationKernelOrth π).smul_mem c hv.2⟩

/-- Membership characterization for `Dynamics.rotationStableSubspace`. -/
@[simp, grind =] lemma mem_rotationStableSubspace_iff (π : PermPair 𝒜) (ℓ v : 𝒜 → ℝ) :
    v ∈ rotationStableSubspace π ℓ ↔ dotProduct v ℓ = 0 ∧ v ∈ rotationKernelOrth π := Iff.rfl

/-- Negative block-length ratio $t = -\bigl(\sum_{i < d - k - 1} \lambda_{\pi_t^{-1}(i)}\bigr) /
\bigl(\sum_{i \ge d - k - 1} \lambda_{\pi_t^{-1}(i)}\bigr)$ parametrizing $E^s(\lambda, \pi)$. -/
noncomputable def rotationStableRatio (π : PermPair 𝒜) (k : ℕ) (ℓ : 𝒜 → ℝ) : ℝ :=
  -((∑ i : Fin (Fintype.card 𝒜) with i.1 < Fintype.card 𝒜 - k - 1, ℓ (π.top.symm i)) /
    (∑ i : Fin (Fintype.card 𝒜) with Fintype.card 𝒜 - k - 1 ≤ i.1, ℓ (π.top.symm i)))

/-- Definitional equality for `Dynamics.rotationStableRatio`. -/
lemma rotationStableRatio_def (π : PermPair 𝒜) (k : ℕ) (ℓ : 𝒜 → ℝ) :
    rotationStableRatio π k ℓ =
      -((∑ i : Fin (Fintype.card 𝒜) with i.1 < Fintype.card 𝒜 - k - 1, ℓ (π.top.symm i)) /
        (∑ i : Fin (Fintype.card 𝒜) with Fintype.card 𝒜 - k - 1 ≤ i.1, ℓ (π.top.symm i))) := rfl

/-- Explicit $1$-parameter description of $E^s(\lambda, \pi)$ in the rotation-shift case:
$v_{\pi_t^{-1}(i)} = a$ for $i < d - k - 1$ and $v_{\pi_t^{-1}(i)} = t a$ for $i \ge d - k - 1$. -/
theorem mem_rotationStableSubspace_iff_of_rotationShift {π : PermPair 𝒜}
    {k : ℕ} (hπ : IsRotationShiftPermPair π k) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (v : 𝒜 → ℝ) :
    v ∈ rotationStableSubspace π ℓ ↔ ∃ a : ℝ, ∀ α : 𝒜, v α =
      if (π.top α : ℕ) < Fintype.card 𝒜 - k - 1 then a else rotationStableRatio π k ℓ * a := by
  have hkd := hπ.2.1; set d := Fintype.card 𝒜; set m₀ : ℕ := d - k - 1
  set S₁ : ℝ := ∑ i : Fin d with i.1 < m₀, ℓ (π.top.symm i)
  set S₂ : ℝ := ∑ i : Fin d with m₀ ≤ i.1, ℓ (π.top.symm i)
  have hS₂_pos : 0 < S₂ := Finset.sum_pos (fun i _ ↦ hℓ (π.top.symm i))
    ⟨⟨m₀, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hdot_ab : ∀ (a b : ℝ) (w : 𝒜 → ℝ),
      (∀ α : 𝒜, w α = if (π.top α : ℕ) < m₀ then a else b) →
      dotProduct w ℓ = a * S₁ + b * S₂ := fun a b w hw ↦ by
    rw [dotProduct, ← Equiv.sum_comp π.top.symm,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < m₀),
      show Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < m₀) =
        Finset.univ.filter (fun i : Fin d ↦ m₀ ≤ i.1) from by ext i; simp [not_lt]]
    have h1 : ∑ i : Fin d with i.1 < m₀, w (π.top.symm i) * ℓ (π.top.symm i) = a * S₁ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hw _, Equiv.apply_symm_apply]; simp [(Finset.mem_filter.mp hi).2]
    have h2 : ∑ i : Fin d with m₀ ≤ i.1, w (π.top.symm i) * ℓ (π.top.symm i) = b * S₂ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hw _, Equiv.apply_symm_apply]; simp [not_lt.mpr (Finset.mem_filter.mp hi).2]
    rw [h1, h2]
  constructor
  · rintro ⟨hdot, horth⟩; rw [mem_rotationKernelOrth_iff_of_rotationShift hπ] at horth
    let a : ℝ := v (π.top.symm ⟨0, by omega⟩); let b : ℝ := v (π.top.symm ⟨m₀, by omega⟩)
    have hval : ∀ α : 𝒜, v α = if (π.top α : ℕ) < m₀ then a else b := fun α ↦ by
      conv_lhs => rw [← π.top.symm_apply_apply α]
      split_ifs with hlt
      · exact horth.1 (π.top α) ⟨0, by omega⟩ hlt (by dsimp; omega)
      · exact horth.2 (π.top α) ⟨m₀, by omega⟩ (Nat.le_of_not_lt hlt) le_rfl
    have hab : a * S₁ + b * S₂ = 0 := by linarith [hdot_ab a b v hval]
    have hb_eq : b = rotationStableRatio π k ℓ * a := by
      change b = -(S₁ / S₂) * a; field_simp [hS₂_pos.ne']; linarith
    exact ⟨a, fun α ↦ by rw [hval α, hb_eq]⟩
  · rintro ⟨a, hv⟩
    refine ⟨?_, (mem_rotationKernelOrth_iff_of_rotationShift hπ v).mpr ⟨?_, ?_⟩⟩
    · rw [hdot_ab a (rotationStableRatio π k ℓ * a) v hv]
      change a * S₁ + -(S₁ / S₂) * a * S₂ = 0; field_simp [hS₂_pos.ne']; ring
    · intro i j hi hj; dsimp only [m₀, d] at hv; simp [hv, hi, hj]
    · intro i j hi hj; dsimp only [m₀, d] at hv; simp [hv, not_lt.mpr hi, not_lt.mpr hj]

/-- For any rotation-shift `π` and positive length vector `ℓ`, $E^s(\lambda, \pi)$ is
$1$-dimensional. -/
theorem finrank_rotationStableSubspace_of_rotationShift {π : PermPair 𝒜}
    {k : ℕ} (hπ : IsRotationShiftPermPair π k) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) :
    Module.finrank ℝ (rotationStableSubspace π ℓ) = 1 := by
  have hkd := hπ.2.1; set d := Fintype.card 𝒜; set m₀ : ℕ := d - k - 1
  have hm₀_pos : 0 < Fintype.card 𝒜 - k - 1 := by omega
  let e : rotationStableSubspace π ℓ ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.1 (π.top.symm ⟨0, by omega⟩)
      invFun := fun a ↦ ⟨fun α ↦ if (π.top α : ℕ) < m₀ then a else rotationStableRatio π k ℓ * a,
        (mem_rotationStableSubspace_iff_of_rotationShift hπ hℓ _).mpr ⟨a, fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by
        obtain ⟨a, ha⟩ := (mem_rotationStableSubspace_iff_of_rotationShift hπ hℓ v.1).mp v.2
        apply Subtype.ext; ext α
        have ha0 : v.1 (π.top.symm ⟨0, by omega⟩) = a := by rw [ha]; simp [hm₀_pos]
        change (if (π.top α : ℕ) < m₀ then v.1 (π.top.symm ⟨0, by omega⟩)
          else rotationStableRatio π k ℓ * v.1 (π.top.symm ⟨0, by omega⟩)) = v.1 α
        rw [ha0, ha α]
      right_inv := fun a ↦ by dsimp only [m₀, d]; simp [hm₀_pos] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

/-- Jump ratio induced at node $j \in \mathrm{Fin}\, d$ by a log-slope vector
$\omega \in \mathbb{R}^{\mathcal{A}}$ over $\pi$:
$\exp(\omega_{\pi_t^{-1}((j - 1) \bmod d)} - \omega_{\pi_t^{-1}(j)})$. -/
noncomputable def logSlopeJumpRatio (π : PermPair 𝒜) (ω : 𝒜 → ℝ)
    (j : Fin (Fintype.card 𝒜)) : ℝ :=
  Real.exp (ω (π.top.symm ⟨(j.1 + Fintype.card 𝒜 - 1) % Fintype.card 𝒜,
    Nat.mod_lt _ j.pos⟩) - ω (π.top.symm j))

/-- Definitional equality for `Dynamics.logSlopeJumpRatio`. -/
lemma logSlopeJumpRatio_def (π : PermPair 𝒜) (ω : 𝒜 → ℝ) (j : Fin (Fintype.card 𝒜)) :
    logSlopeJumpRatio π ω j =
      Real.exp (ω (π.top.symm ⟨(j.1 + Fintype.card 𝒜 - 1) % Fintype.card 𝒜,
        Nat.mod_lt _ j.pos⟩) - ω (π.top.symm j)) := rfl

/-- When `plCircleLift x y` has branch slopes equal to $\exp(\omega_{\pi_t^{-1}(j)})$, its jump
ratio at node $x_j$ coincides with `logSlopeJumpRatio π ω j`. -/
theorem circleJumpRatio_plCircleLift_eq_logSlopeJumpRatio [NeZero (Fintype.card 𝒜)]
    (π : PermPair 𝒜) (ω : 𝒜 → ℝ) {x y : Fin (Fintype.card 𝒜) → ℝ} (hx : StrictMono x)
    (hx_span : x ⟨Fintype.card 𝒜 - 1, Nat.sub_lt (NeZero.pos _) zero_lt_one⟩ <
      x ⟨0, NeZero.pos _⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨Fintype.card 𝒜 - 1, Nat.sub_lt (NeZero.pos _) zero_lt_one⟩ <
      y ⟨0, NeZero.pos _⟩ + 1)
    (hslopes : ∀ j : Fin (Fintype.card 𝒜),
      (extCircleNodes y j.succ - extCircleNodes y j.castSucc) /
        (extCircleNodes x j.succ - extCircleNodes x j.castSucc) = Real.exp (ω (π.top.symm j)))
    (j : Fin (Fintype.card 𝒜)) :
    circleJumpRatio (plCircleLift x y) (x j) = logSlopeJumpRatio π ω j := by
  have hpred : j - 1 = ⟨(j.1 + Fintype.card 𝒜 - 1) % Fintype.card 𝒜, Nat.mod_lt _ j.pos⟩ := by
    apply Fin.ext; rw [Fin.sub_def, Fin.val_mk]
    rcases eq_or_ne (Fintype.card 𝒜) 1 with hd1 | hd1
    · simp [hd1]
    · have hdgt : 1 < Fintype.card 𝒜 :=
        Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (NeZero.pos _)) hd1.symm
      have h1 : ((1 : Fin (Fintype.card 𝒜)) : ℕ) = 1 := by
        rw [show ((1 : Fin (Fintype.card 𝒜)) : ℕ) = 1 % Fintype.card 𝒜 from rfl,
          Nat.mod_eq_of_lt hdgt]
      rw [h1]; by_cases hj : j.1 = 0
      · simp [hj]
      · rw [show Fintype.card 𝒜 - 1 + j.1 = (j.1 - 1) + Fintype.card 𝒜 by omega,
          show j.1 + Fintype.card 𝒜 - 1 = (j.1 - 1) + Fintype.card 𝒜 by omega]
  rw [circleJumpRatio_plCircleLift hx hx_span hy hy_span j, hpred, hslopes, hslopes j,
    ← Real.exp_sub, logSlopeJumpRatio_def]

/-- **Unique stable-space jump-ratio adjustment.** For a rotation-shift permutation pair $\pi$
($0 \le k \le d - 2$), any positive length vector $\lambda$, and any log-slope vector $\omega$,
there exists a unique $v \in E^s(\lambda, \pi)$ such that shifting $\omega$ to $\omega + v$ sets
the jump ratio at the artificial node $j_0 = d - k - 1$ to $1$. -/
theorem existsUnique_mem_rotationStableSubspace_logSlopeJumpRatio_eq_one
    {π : PermPair 𝒜} {k : ℕ} (hπ : IsRotationShiftPermPair π k) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (ω : 𝒜 → ℝ) :
    ∃! v : 𝒜 → ℝ, v ∈ rotationStableSubspace π ℓ ∧
      logSlopeJumpRatio π (ω + v) ⟨Fintype.card 𝒜 - k - 1, by have := hπ.2.1; omega⟩ = 1 := by
  have hkd := hπ.2.1; set d := Fintype.card 𝒜; set m₀ : ℕ := d - k - 1
  let j₀ : Fin d := ⟨m₀, by omega⟩
  let jPred : Fin d := ⟨(j₀.1 + d - 1) % d, Nat.mod_lt _ j₀.pos⟩
  have hjPred_val : jPred.1 = m₀ - 1 := by
    dsimp only [jPred, j₀]; rw [show m₀ + d - 1 = (m₀ - 1) + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hS₁_pos : 0 < ∑ i : Fin d with i.1 < m₀, ℓ (π.top.symm i) :=
    Finset.sum_pos (fun i _ ↦ hℓ (π.top.symm i))
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  have hS₂_pos : 0 < ∑ i : Fin d with m₀ ≤ i.1, ℓ (π.top.symm i) :=
    Finset.sum_pos (fun i _ ↦ hℓ (π.top.symm i))
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have ht_neg : rotationStableRatio π k ℓ < 0 := by
    rw [rotationStableRatio_def]; exact neg_neg_of_pos (div_pos hS₁_pos hS₂_pos)
  have h1t_ne : 1 - rotationStableRatio π k ℓ ≠ 0 := by linarith
  let a₀ : ℝ := (ω (π.top.symm j₀) - ω (π.top.symm jPred)) / (1 - rotationStableRatio π k ℓ)
  let v₀ : 𝒜 → ℝ := fun α ↦ if (π.top α : ℕ) < m₀ then a₀ else rotationStableRatio π k ℓ * a₀
  have hlt1 : (jPred : ℕ) < m₀ := by rw [hjPred_val]; omega
  have hlt2 : ¬ (j₀ : ℕ) < m₀ := by dsimp [j₀]; omega
  refine ⟨v₀, ⟨(mem_rotationStableSubspace_iff_of_rotationShift hπ hℓ v₀).mpr ⟨a₀, fun _ ↦ rfl⟩,
    ?_⟩, ?_⟩
  · rw [logSlopeJumpRatio_def, Pi.add_apply, Pi.add_apply]
    change Real.exp (ω (π.top.symm jPred) + v₀ (π.top.symm jPred) -
      (ω (π.top.symm j₀) + v₀ (π.top.symm j₀))) = 1
    simp only [v₀, Equiv.apply_symm_apply, hlt1, hlt2, ↓reduceIte, Real.exp_eq_one_iff]
    have ha_eq := div_mul_cancel₀ (ω (π.top.symm j₀) - ω (π.top.symm jPred)) h1t_ne; linarith
  · rintro v ⟨hv_mem, hjr⟩
    obtain ⟨a, ha⟩ := (mem_rotationStableSubspace_iff_of_rotationShift hπ hℓ v).mp hv_mem
    rw [logSlopeJumpRatio_def, Pi.add_apply, Pi.add_apply, Real.exp_eq_one_iff] at hjr
    change ω (π.top.symm jPred) + v (π.top.symm jPred) -
      (ω (π.top.symm j₀) + v (π.top.symm j₀)) = 0 at hjr
    rw [ha (π.top.symm jPred), ha (π.top.symm j₀), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at hjr
    dsimp only [m₀, d] at hlt1 hlt2; simp only [hlt1, hlt2, ↓reduceIte] at hjr
    have ha_eq : a = a₀ := (eq_div_iff h1t_ne).mpr (by linarith)
    ext α; rw [ha α, ha_eq]

/-- Under any shift $v \in E^s(\lambda, \pi)$, `logSlopeJumpRatio` is unchanged at every interior
node $j \neq 0, d - k - 1$. -/
theorem logSlopeJumpRatio_add_of_mem_rotationShift
    {π : PermPair 𝒜} {k : ℕ} (hπ : IsRotationShiftPermPair π k) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (ω : 𝒜 → ℝ) {v : 𝒜 → ℝ} (hv : v ∈ rotationStableSubspace π ℓ)
    {j : Fin (Fintype.card 𝒜)} (hj0 : j.1 ≠ 0) (hjm : j.1 ≠ Fintype.card 𝒜 - k - 1) :
    logSlopeJumpRatio π (ω + v) j = logSlopeJumpRatio π ω j := by
  obtain ⟨a, ha⟩ := (mem_rotationStableSubspace_iff_of_rotationShift hπ hℓ v).mp hv
  have hkd := hπ.2.1; set m₀ : ℕ := Fintype.card 𝒜 - k - 1
  have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
  have hpred_val : (j.1 + Fintype.card 𝒜 - 1) % Fintype.card 𝒜 = j.1 - 1 := by
    rw [show j.1 + Fintype.card 𝒜 - 1 = (j.1 - 1) + Fintype.card 𝒜 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  have hsame : (j.1 + Fintype.card 𝒜 - 1) % Fintype.card 𝒜 < m₀ ↔ j.1 < m₀ := by
    rw [hpred_val]; omega
  rw [logSlopeJumpRatio_def, logSlopeJumpRatio_def, Pi.add_apply, Pi.add_apply,
    ha (π.top.symm _), ha (π.top.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only; simp only [hsame]; split_ifs <;> (congr 1; ring)

end RotationShiftPermPair

section RotationShiftWitnesses

/-- Positive rotation-shift `PermPair` witness for $d = 3, k = 0$: irreducibility, $2$-orbit
singularity permutation, $1$-dimensional kernel of $\Omega^\pi$, and $1$-dimensional stable
subspace. -/
theorem rotationTypePermPair_fin3_zero_witness :
    let π := rotationTypePermPair 3 0 (by omega)
    IsRotationShiftPermPair π 0 ∧ IsIrreduciblePermPair π ∧
      Nat.card (ietSingularityOrbit π) = 2 ∧
      Module.finrank ℝ (LinearMap.ker (ietIntersectionLin π)) = 1 ∧
      Module.finrank ℝ (rotationStableSubspace π (fun _ ↦ 1)) = 1 := by
  have hπ := isRotationShiftPermPair_rotationTypePermPair 3 0 (by omega)
  exact ⟨hπ, isIrreduciblePermPair_of_rotationShift hπ,
    by simpa [Fintype.card_fin] using
      natCard_quotient_sameCycle_ietSingularityPerm_of_rotationShift hπ,
    by simpa [Fintype.card_fin] using finrank_ker_ietIntersectionLin_of_rotationShift hπ,
    finrank_rotationStableSubspace_of_rotationShift hπ (fun _ ↦ zero_lt_one)⟩

/-- Negative witness for `IsRotationShiftPermPair`: the identity permutation pair on `Fin 3` is
not of rotation-shift type for any $k$. -/
theorem not_isRotationShiftPermPair_id_fin3 (k : ℕ) :
    ¬ IsRotationShiftPermPair (⟨Equiv.refl (Fin 3), Equiv.refl (Fin 3)⟩ : PermPair (Fin 3)) k := by
  rintro ⟨_, hkd, hmod⟩
  have h0 := hmod 0; change (0 : ℕ) = (0 + k + 1) % 3 at h0
  have hk : k ≤ 1 := by simpa [Fintype.card_fin] using hkd
  interval_cases k <;> simp at h0

end RotationShiftWitnesses

end Dynamics
