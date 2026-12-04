module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.SUnitApproximation.PseudoPisot
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.NumberTheory.DiophantineApproximation.SUnitApproximation.ConjugateLinearForm
import PaperLib.NumberTheory.DiophantineApproximation.SUnitApproximation.SubspaceConfinement
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Height.SInteger

/-!
# The Corvaja–Zannier Theorem and Mahler's Power Inequality

This module establishes the Corvaja–Zannier Main Theorem on rational approximations to multiples
$\delta q u$ drawn from a finitely generated multiplicative group $\Gamma \le \mathbb{R}^\times$
of real algebraic numbers, together with its specialization to $\mathbb{Q}^\times$, Mahler's
1957 exponential approximation inequality $\|r^n\|_{\mathbb{Z}} \le \theta^n$, and the sharpness
of the pseudo-Pisot exclusion along quadratic Pisot powers $(1 + \sqrt{2})^{2k}$. All results are
proved under standard Lean axioms.

## Main results

- `PaperLib.DiophantineApproximation.finite_corvajaZannier`: Corvaja–Zannier Main Theorem,
  asserting finiteness of pairs $(q, u) \in \mathbb{Z} \times \Gamma$ such that
  $|\delta q u| > 1$, $\delta q u$ is not pseudo-Pisot, and
  $0 < \|\delta q u\|_{\mathbb{Z}} < H(u)^{-\varepsilon} |q|^{-d - \varepsilon}$ where
  $d = [\mathbb{Q}(u) : \mathbb{Q}]$.
- `PaperLib.Rat.finite_corvajaZannier`: specialization of
  `PaperLib.DiophantineApproximation.finite_corvajaZannier` to finitely generated subgroups
  $\Gamma \le \mathbb{Q}^\times$ and $\delta \in \mathbb{Q}^\times$.
- `PaperLib.Rat.finite_mahler_power_pos`, `PaperLib.Rat.finite_mahler_power`: Mahler's 1957
  theorem on the finiteness of $n \in \mathbb{N}$ satisfying $\|r^n\|_{\mathbb{Z}} \le \theta^n$
  for a non-integral rational $r > 1$ and $\theta \in (0, 1)$.
- `PaperLib.DiophantineApproximation.corvajaZannier_sharpness_one_add_sqrt_two_pow`: sharpness
  witness showing that $u_k = (1 + \sqrt{2})^{2k}$ ($k \ge 1$) is a degree-$2$ Pisot (hence
  pseudo-Pisot) unit with
  $0 < \|u_k\|_{\mathbb{Z}} = M(u_k)^{-1} = H(u_k)^{-2} < H(u_k)^{-1} < H(u_k)^{-1/2}$.

## References

- P. Corvaja and U. Zannier, *On the rational approximations to the powers of an algebraic number:
  Solution of two problems of Mahler and Mendès France*, Acta Math. **193** (2004), 175–191,
  `doi:10.1007/bf02392563`.
- K. Mahler, *On the fractional parts of the powers of a rational number (II)*, Mathematika **4**
  (1957), 122–124, `doi:10.1112/s0025579300001170`.
- W. M. Schmidt, *Norm Form Equations*, Ann. of Math. **96** (1972), 526–551,
  `doi:10.2307/1970824`.
- W. M. Schmidt, *Diophantine Approximations and Diophantine Equations*, Lecture Notes in
  Mathematics **1467**, Springer, 1991, `doi:10.1007/bfb0098246`, `ISBN 9783540540588`.
- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2001,
  `doi:10.1017/cbo9780511542879`, `ISBN 9780521846158`.
-/

public section

open AbsoluteValue Finset Height IsDedekindDomain Module NumberField Polynomial
open PaperLib.DiophantineApproximation
open scoped IntermediateField NumberField

section CorvajaZannierHelpers

private abbrev CZSmallSet (d : ℕ) (Γ : Subgroup ℝˣ) (δ ε B : ℝ) : Set (ℤ × Γ) :=
  {p : ℤ × Γ |
    1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
    0 < Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
    Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
      NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) * |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
    NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ≤ B}

private abbrev CZVanishSet (d : ℕ) (Γ : Subgroup ℝˣ) (δ ε : ℝ)
    (F : IntermediateField ℚ ℝ) (L : IntermediateField ℚ ℂ)
    (τ : (F →ₐ[ℚ] L) → (L ≃ₐ[ℚ] L)) (φ_Γ : Γ →* Lˣ)
    {m : ℕ} (ψ : Fin m → (F →ₐ[ℚ] L)) (a : Fin m → L) : Set (ℤ × Γ) :=
  {p : ℤ × Γ |
    ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = F ∧
    1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
    ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
    0 < Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
    Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
      NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) * |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
    ∃ J : Finset (Fin m), J.Nonempty ∧
      ∑ k ∈ J, a k * τ (ψ k) ((φ_Γ p.2 : Lˣ) : L) = 0}

private abbrev CZLinFormSet (d : ℕ) (Γ : Subgroup ℝˣ) (δ ε : ℝ)
    (F : IntermediateField ℚ ℝ) (L : IntermediateField ℚ ℂ)
    (τ : (F →ₐ[ℚ] L) → (L ≃ₐ[ℚ] L)) (φ_Γ : Γ →* Lˣ)
    {m : ℕ} (ψ : Fin m → (F →ₐ[ℚ] L)) (a : Fin m → L) (C : ℝ) : Set (ℤ × Γ) :=
  {p : ℤ × Γ |
    1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
    0 < Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
    Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
      NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) * |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
    |(round (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) : ℝ) - δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| =
      |(p.1 : ℝ)| * ‖∑ k : Fin m, ((a k * τ (ψ k) ((φ_Γ p.2 : Lˣ) : L) : L) : ℂ)‖ ∧
    1 ≤ |(p.1 : ℝ)| * C * (⨆ k : Fin m, ‖((τ (ψ k) ((φ_Γ p.2 : Lˣ) : L) : L) : ℂ)‖) ∧
    ∀ J : Finset (Fin m), J.Nonempty → ∑ k ∈ J, a k * τ (ψ k) ((φ_Γ p.2 : Lˣ) : L) ≠ 0}

private abbrev CZIndHyp (d : ℕ) : Prop :=
  ∀ m < d, 1 ≤ m →
    ∀ {Γ' : Subgroup ℝˣ}, Γ'.FG → (∀ u ∈ Γ', IsAlgebraic ℚ ((u : ℝˣ) : ℝ)) →
      ∀ {δ' : ℝ}, δ' ≠ 0 → IsAlgebraic ℚ δ' → ∀ {ε' : ℝ}, 0 < ε' →
        {p : ℤ × Γ' |
          Module.finrank ℚ ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = m ∧
          1 < |δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
          ¬ IsPseudoPisot (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
          0 < Real.distInt (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
          Real.distInt (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
            NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε') *
              |(p.1 : ℝ)| ^ (-(m : ℝ) - ε')}.Finite

private lemma corvajaZannier_subspace_eq_delta {d : ℕ} (hd : 1 ≤ d)
    {Γ : Subgroup ℝˣ} (hΓ : Γ.FG) (halgΓ : ∀ u ∈ Γ, IsAlgebraic ℚ ((u : ℝˣ) : ℝ))
    {δ : ℝ} (hδ₀ : δ ≠ 0) (hδalg : IsAlgebraic ℚ δ) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (F : IntermediateField ℚ ℝ) [NumberField F] (hF_deg : Module.finrank ℚ F = d)
    (L : IntermediateField ℚ ℂ)
    (ι_F : F →ₐ[ℚ] L) (hι_F : ∀ x : F, ((ι_F x : L) : ℂ) = (x : ℝ))
    (e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] L))
    (τ : (F →ₐ[ℚ] L) → (L ≃ₐ[ℚ] L))
    (hτ_apply : ∀ ψ : F →ₐ[ℚ] L, ∀ x : F, τ ψ (ι_F x) = ψ x)
    (htrace_F : ∀ x : F, algebraMap ℚ L (Algebra.trace ℚ F x) = ∑ ψ : F →ₐ[ℚ] L, ψ x)
    (hpisot_F : ∀ x : F, IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ → 1 < |(x : ℝ)| →
      (∃ p : ℤ, Algebra.trace ℚ F x = (p : ℚ)) → ¬ IsPseudoPisot (x : ℝ) →
      ∃ ψ : F →ₐ[ℚ] L, ψ ≠ ι_F ∧ 1 ≤ ‖((ψ x : L) : ℂ)‖)
    (φ_Γ : Γ →* Lˣ)
    (hφ_eq : ∀ u : Γ, ∀ huF : ((u : ℝˣ) : ℝ) ∈ F,
      ((φ_Γ u : Lˣ) : L) = ι_F ⟨((u : ℝˣ) : ℝ), huF⟩)
    (hsmall_height_pairs : ∀ B : ℝ, (CZSmallSet d Γ δ ε B).Finite)
    (hvanish_subsum_fin : ∀ {m : ℕ} (ψ : Fin m → (F →ₐ[ℚ] L)), Function.Injective ψ →
      ∀ (a : Fin m → L), (∀ k, a k ≠ 0) → (CZVanishSet d Γ δ ε F L τ φ_Γ ψ a).Finite)
    (hlinform_bound_fin : ∀ {m : ℕ}, 1 ≤ m → ∀ (ψ : Fin m → (F →ₐ[ℚ] L))
      (a : Fin m → L), (∀ k, a k ≠ 0) → ∀ {C : ℝ}, 0 < C →
        (CZLinFormSet d Γ δ ε F L τ φ_Γ ψ a C).Finite)
    (ih : CZIndHyp d) (hδ_in_F : δ ∈ F) :
    {p : ℤ × Γ |
      ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = F ∧
      1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
      ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      0 < Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
        NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) * |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
      ∀ huF : ((p.2 : ℝˣ) : ℝ) ∈ F,
        (round (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) : ℚ) =
          (p.1 : ℚ) * Algebra.trace ℚ F (⟨δ, hδ_in_F⟩ * ⟨((p.2 : ℝˣ) : ℝ), huF⟩)}.Finite := by
  classical
  let δ_F : F := ⟨δ, hδ_in_F⟩
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hF_deg]
  by_cases hd1 : d = 1
  · refine Set.finite_empty.subset ?_
    rintro ⟨q, u⟩ ⟨huF, _, _, hpos, _, htr⟩
    have hu_in : ((u : ℝˣ) : ℝ) ∈ F :=
      huF ▸ IntermediateField.mem_adjoin_simple_self ℚ ((u : ℝˣ) : ℝ)
    let u_F : F := ⟨((u : ℝˣ) : ℝ), hu_in⟩
    have hp_eq : (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ) =
        Algebra.trace ℚ F ((q : ℚ) • (δ_F * u_F)) := by
      rw [htr hu_in, map_smul, smul_eq_mul]
    have hlin_top : LinearMap.range (Algebra.linearMap ℚ F) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap ℚ F)),
        Module.finrank_self, hF_deg, hd1]
    obtain ⟨r, hr⟩ := LinearMap.mem_range.mp
      (hlin_top ▸ Submodule.mem_top : (q : ℚ) • (δ_F * u_F) ∈ _)
    have htr_r : Algebra.trace ℚ F ((q : ℚ) • (δ_F * u_F)) = r := by
      rw [← hr, Algebra.linearMap_apply, Algebra.trace_algebraMap, hF_deg, hd1, one_smul]
    have hr_int : (r : ℝ) = (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) := by
      exact_mod_cast (htr_r.symm.trans hp_eq.symm)
    have hval_r : δ * (q : ℝ) * ((u : ℝˣ) : ℝ) = (r : ℝ) := by
      have h1 := congrArg Subtype.val hr.symm
      change ((q : ℚ) : ℝ) * (δ * ((u : ℝˣ) : ℝ)) = (r : ℝ) at h1
      rw [← h1, Rat.cast_intCast]
      ring
    rw [hval_r, hr_int, Real.distInt_intCast] at hpos
    exact lt_irrefl 0 hpos
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨G, hG_clos, hG_fin⟩ := (Subgroup.fg_iff Γ).mp hΓ
    let u_δ : ℝˣ := Units.mk0 δ hδ₀
    let Γ_tilde : Subgroup ℝˣ := Subgroup.closure (insert u_δ (Γ : Set ℝˣ))
    have hΓ_tilde_fg : Γ_tilde.FG := by
      rw [Subgroup.fg_iff]
      refine ⟨insert u_δ G, le_antisymm ?_ ?_, hG_fin.insert u_δ⟩
      · rw [Subgroup.closure_le]
        rintro x (rfl | hxG)
        · exact Subgroup.subset_closure (Set.mem_insert u_δ _)
        · exact Subgroup.subset_closure
            (Set.mem_insert_of_mem _ (hG_clos ▸ Subgroup.subset_closure hxG))
      · rw [Subgroup.closure_le]
        rintro x (rfl | hxΓ)
        · exact Subgroup.subset_closure (Set.mem_insert u_δ _)
        · rw [← hG_clos] at hxΓ
          exact Subgroup.closure_mono (Set.subset_insert u_δ G) hxΓ
    have halg_tilde : ∀ v ∈ Γ_tilde, IsAlgebraic ℚ ((v : ℝˣ) : ℝ) := by
      intro v hv
      induction hv using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hxΓ
        · exact hδalg
        · exact halgΓ x hxΓ
      | one => simpa using isAlgebraic_one
      | mul x y _ _ ihx ihy => simpa using ihx.mul ihy
      | inv x _ ihx => simpa using ihx.inv
    let shiftδ : ℤ × Γ → ℤ × Γ_tilde := fun p ↦ (p.1, ⟨u_δ * p.2.1,
      Subgroup.mul_mem Γ_tilde
        (Subgroup.subset_closure (Set.mem_insert u_δ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ p.2.2))⟩)
    let FinSub : Set (ℤ × Γ) :=
      ⋃ d' ∈ (Finset.Icc 1 (d - 1) : Set ℕ),
        shiftδ ⁻¹'
          {p' : ℤ × Γ_tilde |
            Module.finrank ℚ ℚ⟮((p'.2 : ℝˣ) : ℝ)⟯ = d' ∧
            1 < |(1 : ℝ) * (p'.1 : ℝ) * ((p'.2 : ℝˣ) : ℝ)| ∧
            ¬ IsPseudoPisot ((1 : ℝ) * (p'.1 : ℝ) * ((p'.2 : ℝˣ) : ℝ)) ∧
            0 < Real.distInt ((1 : ℝ) * (p'.1 : ℝ) * ((p'.2 : ℝˣ) : ℝ)) ∧
            Real.distInt ((1 : ℝ) * (p'.1 : ℝ) * ((p'.2 : ℝˣ) : ℝ)) <
              NumberField.absMulHeight₁ ((p'.2 : ℝˣ) : ℝ) ^ (-(ε / 2)) *
                |(p'.1 : ℝ)| ^ (-(d' : ℝ) - ε / 2)}
    have hFinSub_fin : FinSub.Finite := by
      dsimp only [FinSub]
      refine (Finset.Icc 1 (d - 1)).finite_toSet.biUnion fun d' hd' ↦ ?_
      have hih := ih d' (by have := (Finset.mem_Icc.mp hd').2; omega)
        (Finset.mem_Icc.mp hd').1 hΓ_tilde_fg halg_tilde one_ne_zero isAlgebraic_one
        (half_pos hε)
      refine hih.preimage fun ⟨q₁, u₁⟩ _ ⟨q₂, u₂⟩ _ h ↦ ?_
      dsimp only [shiftδ] at h
      exact Prod.ext (congrArg (fun p : ℤ × Γ_tilde ↦ p.1) h)
        (Subtype.ext (mul_left_cancel (congrArg (fun x : Γ_tilde ↦ x.1) (congrArg Prod.snd h))))
    let I₀ : Finset (F →ₐ[ℚ] L) := Finset.univ.filter fun ψ : F →ₐ[ℚ] L ↦ ψ ≠ ι_F
    have hI₀_card : I₀.card = d - 1 := by
      have h1 : I₀ = Finset.univ.erase ι_F := by ext ψ; simp [I₀]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ ι_F), Finset.card_univ,
        Fintype.card_congr e.symm, hcard_idx]
    have hI₀_pos : 1 ≤ I₀.card := by omega
    let m : ℕ := I₀.card
    let e₀ : Fin m ≃ I₀ := I₀.equivFin.symm
    let a_sub : Fin m → L := fun k ↦ -(e₀ k).1 δ_F
    have ha_sub : ∀ k : Fin m, a_sub k ≠ 0 := fun k ↦
      neg_ne_zero.mpr ((map_ne_zero_iff _ (e₀ k).1.injective).mpr
        (fun h0 ↦ hδ₀ (congrArg Subtype.val h0)))
    let C_δ : ℝ := 1 + ∑ ψ : F →ₐ[ℚ] L, ‖((ψ δ_F : L) : ℂ)‖
    have hC_δ_pos : 0 < C_δ := by
      have : 0 ≤ ∑ ψ : F →ₐ[ℚ] L, ‖((ψ δ_F : L) : ℂ)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    refine (hFinSub_fin.union ((hsmall_height_pairs (NumberField.absMulHeight₁ δ ^ (2 / ε))).union
      ((hvanish_subsum_fin (fun k ↦ (e₀ k).1)
        (fun k₁ k₂ h ↦ e₀.injective (Subtype.ext h)) a_sub ha_sub).union
        (hlinform_bound_fin hI₀_pos (fun k ↦ (e₀ k).1) a_sub ha_sub hC_δ_pos)))).subset ?_
    rintro ⟨q, u⟩ ⟨huF, hgt1, hnotpp, hpos, hlt, htr⟩
    have hu_in : ((u : ℝˣ) : ℝ) ∈ F :=
      huF ▸ IntermediateField.mem_adjoin_simple_self ℚ ((u : ℝˣ) : ℝ)
    by_cases hB : NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ≤
        NumberField.absMulHeight₁ δ ^ (2 / ε)
    · exact Or.inr (Or.inl ⟨hgt1, hpos, hlt, hB⟩)
    push Not at hB
    have hδu_le : ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯ ≤ F :=
      IntermediateField.adjoin_simple_le_iff.mpr (F.mul_mem hδ_in_F hu_in)
    have : FiniteDimensional ℚ ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯ :=
      IntermediateField.adjoin.finiteDimensional (hδalg.mul (halgΓ u.1 u.2)).isIntegral
    have hδu_fin_le : Module.finrank ℚ ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯ ≤ d := by
      rw [← hF_deg]
      exact LinearMap.finrank_le_finrank_of_injective
        (f := (IntermediateField.inclusion hδu_le).toLinearMap)
        (IntermediateField.inclusion hδu_le).injective
    by_cases hδu_lt : Module.finrank ℚ ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯ < d
    · left
      have hd'_pos : 1 ≤ Module.finrank ℚ ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯ := Module.finrank_pos
      refine Set.mem_iUnion₂.mpr ⟨Module.finrank ℚ ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯,
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hd'_pos, by omega⟩), ?_⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, shiftδ, u_δ, Units.val_mul, Units.val_mk0]
      have hmul1 : (1 : ℝ) * (q : ℝ) * (δ * ((u : ℝˣ) : ℝ)) =
          δ * (q : ℝ) * ((u : ℝˣ) : ℝ) := by ring
      refine ⟨rfl, hmul1.symm ▸ hgt1, hmul1.symm ▸ hnotpp, hmul1.symm ▸ hpos, ?_⟩
      rw [hmul1]
      refine hlt.trans_le ?_
      have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hgt1; linarith
      have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
      have hHu_ge : 1 ≤ NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
        NumberField.one_le_absMulHeight₁ _
      have hHu_pos : 0 < NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := zero_lt_one.trans_le hHu_ge
      have hHδu_ge : 1 ≤ NumberField.absMulHeight₁ (δ * ((u : ℝˣ) : ℝ)) :=
        NumberField.one_le_absMulHeight₁ _
      have hHδu_pos : 0 < NumberField.absMulHeight₁ (δ * ((u : ℝˣ) : ℝ)) :=
        zero_lt_one.trans_le hHδu_ge
      have hHδ_ge : 1 ≤ NumberField.absMulHeight₁ δ := NumberField.one_le_absMulHeight₁ δ
      have hHδ_le_u : NumberField.absMulHeight₁ δ ≤
          NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := by
        have h1 : (NumberField.absMulHeight₁ δ ^ (2 / ε)) ^ (ε / 2) ≤
            NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (ε / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hHδ_ge) _) hB.le (half_pos hε).le
        rw [← Real.rpow_mul (zero_le_one.trans hHδ_ge),
          show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h1
        exact h1.trans (Real.rpow_le_self_of_one_le hHu_ge (by linarith))
      have hHδu_mul : NumberField.absMulHeight₁ (δ * ((u : ℝˣ) : ℝ)) ≤
          NumberField.absMulHeight₁ δ * NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := by
        let u_F : F := ⟨((u : ℝˣ) : ℝ), hu_in⟩
        have h1 : NumberField.absMulHeight₁ (δ_F * u_F) =
            NumberField.absMulHeight₁ (δ * ((u : ℝˣ) : ℝ)) :=
          (NumberField.absMulHeight₁_map F.val.toRingHom (δ_F * u_F)).symm
        have h2 : NumberField.absMulHeight₁ δ_F = NumberField.absMulHeight₁ δ :=
          (NumberField.absMulHeight₁_map F.val.toRingHom δ_F).symm
        have h3 : NumberField.absMulHeight₁ u_F = NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
          (NumberField.absMulHeight₁_map F.val.toRingHom u_F).symm
        rw [← h1, ← h2, ← h3, NumberField.absMulHeight₁_eq_rpow,
          NumberField.absMulHeight₁_eq_rpow, NumberField.absMulHeight₁_eq_rpow,
          ← Real.mul_rpow (Height.mulHeight₁_nonneg _) (Height.mulHeight₁_nonneg _)]
        exact Real.rpow_le_rpow (Height.mulHeight₁_nonneg _) (Height.mulHeight₁_mul_le _ _)
          (by positivity)
      have hHδu_le : NumberField.absMulHeight₁ (δ * ((u : ℝˣ) : ℝ)) ≤
          NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ 2 := by
        calc NumberField.absMulHeight₁ (δ * ((u : ℝˣ) : ℝ))
            ≤ NumberField.absMulHeight₁ δ * NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := hHδu_mul
          _ ≤ NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) *
                NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
              mul_le_mul_of_nonneg_right hHδ_le_u hHu_pos.le
          _ = NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ 2 := (sq _).symm
      have hH_pow_le : NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) ≤
          NumberField.absMulHeight₁ (δ * ((u : ℝˣ) : ℝ)) ^ (-(ε / 2)) := by
        calc NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε)
            = (NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (2 : ℕ)) ^ (-(ε / 2)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hHu_pos.le]; congr 1; ring
          _ ≤ NumberField.absMulHeight₁ (δ * ((u : ℝˣ) : ℝ)) ^ (-(ε / 2)) :=
              Real.rpow_le_rpow_of_nonpos hHδu_pos hHδu_le (by linarith)
      have hq_pow_le : |(q : ℝ)| ^ (-(d : ℝ) - ε) ≤
          |(q : ℝ)| ^ (-(Module.finrank ℚ ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯ : ℝ) - ε / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le hq_ge ?_
        have hd'_le : (Module.finrank ℚ ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯ : ℝ) + 1 ≤ (d : ℝ) := by
          exact_mod_cast hδu_lt
        linarith
      exact mul_le_mul hH_pow_le hq_pow_le (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg hHδu_pos.le _)
    · have hδu_eq : ℚ⟮δ * ((u : ℝˣ) : ℝ)⟯ = F :=
        IntermediateField.eq_of_le_of_finrank_eq hδu_le
          ((le_antisymm hδu_fin_le (not_lt.mp hδu_lt)).trans hF_deg.symm)
      by_cases hvan : ∃ J : Finset (Fin m), J.Nonempty ∧
          ∑ k ∈ J, a_sub k * τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) = 0
      · exact Or.inr (Or.inr (Or.inl ⟨huF, hgt1, hnotpp, hpos, hlt, hvan⟩))
      · push Not at hvan
        let u_F : F := ⟨((u : ℝˣ) : ℝ), hu_in⟩
        have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hgt1; linarith
        have hp_eq : (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ) =
            (q : ℚ) * Algebra.trace ℚ F (δ_F * u_F) := htr hu_in
        have hdiff_eq :
            |(round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) - δ * (q : ℝ) * ((u : ℝˣ) : ℝ)| =
              |(q : ℝ)| *
                ‖∑ k : Fin m, ((a_sub k * τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ := by
          have hsum_all :
              ((algebraMap ℚ L (Algebra.trace ℚ F (δ_F * u_F)) : L) : ℂ) =
                (((δ_F * u_F : F) : ℝ) : ℂ) +
                  ∑ k : Fin m, (((e₀ k).1 (δ_F * u_F) : L) : ℂ) := by
            have h1 := congrArg L.val (htrace_F (δ_F * u_F))
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ι_F),
              map_add L.val, map_sum L.val] at h1
            have hI₀_er : Finset.univ.erase ι_F = I₀ := by ext ψ; simp [I₀]
            rw [hI₀_er, ← Finset.sum_coe_sort I₀ (fun ψ ↦ L.val (ψ (δ_F * u_F))),
              ← Equiv.sum_comp e₀] at h1
            change L.val (algebraMap ℚ L (Algebra.trace ℚ F (δ_F * u_F))) = _
            rw [h1]
            congr 1
            exact hι_F (δ_F * u_F)
          have hsub_C :
              ((round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) : ℂ) -
                ((δ * (q : ℝ) * ((u : ℝˣ) : ℝ) : ℝ) : ℂ) =
                -(q : ℂ) * ∑ k : Fin m,
                  ((a_sub k * τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) : L) : ℂ) := by
            have hp_C : ((round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) : ℂ) =
                (q : ℂ) * ((algebraMap ℚ L (Algebra.trace ℚ F (δ_F * u_F)) : L) : ℂ) := by
              have h1 : (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) =
                  (q : ℝ) * (Algebra.trace ℚ F (δ_F * u_F) : ℝ) := by exact_mod_cast hp_eq
              rw [h1]; simp
            rw [hp_C, hsum_all]
            have hδu_C : ((δ * (q : ℝ) * ((u : ℝˣ) : ℝ) : ℝ) : ℂ) =
                (q : ℂ) * (((δ_F * u_F : F) : ℝ) : ℂ) := by
              change ((δ * (q : ℝ) * ((u : ℝˣ) : ℝ) : ℝ) : ℂ) =
                (q : ℂ) * ((δ * ((u : ℝˣ) : ℝ) : ℝ) : ℂ)
              push_cast; ring
            rw [hδu_C, ← mul_sub, add_sub_cancel_left, neg_mul, ← mul_neg,
              ← Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hτ_u : τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) = (e₀ k).1 u_F := by
              rw [hφ_eq u hu_in]; exact hτ_apply (e₀ k).1 u_F
            rw [hτ_u, map_mul (e₀ k).1]
            change L.val ((e₀ k).1 δ_F * (e₀ k).1 u_F) = -L.val (-(e₀ k).1 δ_F * (e₀ k).1 u_F)
            rw [neg_mul, map_neg, neg_neg]
          have hnorm_C := congrArg norm hsub_C
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg,
            Complex.norm_intCast] at hnorm_C
          exact hnorm_C
        have hα_top : IntermediateField.adjoin ℚ ({(q : ℚ) • (δ_F * u_F)} : Set F) = ⊤ := by
          refine eq_top_iff.mpr fun y _ ↦ ?_
          have hcoe : (((q : ℚ) • (δ_F * u_F) : F) : ℝ) = ((q : ℚ) : ℝ) * (δ * ((u : ℝˣ) : ℝ)) :=
            rfl
          have hadj_eq : ℚ⟮(((q : ℚ) • (δ_F * u_F) : F) : ℝ)⟯ = F := by
            rw [hcoe]
            refine le_antisymm ?_ ?_
            · rw [IntermediateField.adjoin_simple_le_iff, ← hδu_eq]
              exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ (q : ℚ))
                (IntermediateField.mem_adjoin_simple_self ℚ _)
            · rw [← hδu_eq, IntermediateField.adjoin_simple_le_iff]
              have hinv : δ * ((u : ℝˣ) : ℝ) =
                  ((q : ℚ)⁻¹ : ℝ) * (((q : ℚ) : ℝ) * (δ * ((u : ℝˣ) : ℝ))) := by
                have hqR : ((q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hq0
                field_simp [hqR]
              have hmem : ((q : ℚ) : ℝ)⁻¹ * (((q : ℚ) : ℝ) * (δ * ((u : ℝˣ) : ℝ))) ∈
                  ℚ⟮((q : ℚ) : ℝ) * (δ * ((u : ℝˣ) : ℝ))⟯ :=
                IntermediateField.mul_mem _ (by simp)
                  (IntermediateField.mem_adjoin_simple_self ℚ _)
              rwa [← hinv] at hmem
          have hy_in : (y : ℝ) ∈ ℚ⟮(((q : ℚ) • (δ_F * u_F) : F) : ℝ)⟯ := hadj_eq.symm ▸ y.2
          have hle_map : ℚ⟮(((q : ℚ) • (δ_F * u_F) : F) : ℝ)⟯ ≤
              (IntermediateField.adjoin ℚ ({(q : ℚ) • (δ_F * u_F)} : Set F)).map F.val :=
            IntermediateField.adjoin_simple_le_iff.mpr
              ⟨(q : ℚ) • (δ_F * u_F), IntermediateField.mem_adjoin_simple_self ℚ _, rfl⟩
          have hmem_map := hle_map hy_in
          rw [IntermediateField.mem_map] at hmem_map
          rcases hmem_map with ⟨z, hz, hzy⟩
          exact Subtype.ext hzy ▸ hz
        have hα_gt1 : 1 < |(((q : ℚ) • (δ_F * u_F) : F) : ℝ)| := by
          change 1 < |((q : ℚ) : ℝ) * (δ * ((u : ℝˣ) : ℝ))|
          simpa [Rat.cast_intCast, mul_comm, mul_left_comm, mul_assoc] using hgt1
        have hα_tr : ∃ m_tr : ℤ, Algebra.trace ℚ F ((q : ℚ) • (δ_F * u_F)) = (m_tr : ℚ) :=
          ⟨round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)), by rw [hp_eq, map_smul, smul_eq_mul]⟩
        have hα_notpp : ¬ IsPseudoPisot (((q : ℚ) • (δ_F * u_F) : F) : ℝ) := by
          change ¬ IsPseudoPisot (((q : ℚ) : ℝ) * (δ * ((u : ℝˣ) : ℝ)))
          simpa [Rat.cast_intCast, mul_comm, mul_left_comm, mul_assoc] using hnotpp
        obtain ⟨ψ₀, hψ₀_ne, hψ₀_norm⟩ := hpisot_F _ hα_top hα_gt1 hα_tr hα_notpp
        let k₀ : Fin m := e₀.symm ⟨ψ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ₀_ne⟩⟩
        have hk₀_eq : (e₀ k₀).1 = ψ₀ := by simp [k₀]
        have hsup_ge : 1 ≤ |(q : ℝ)| * C_δ *
            (⨆ k : Fin m, ‖((τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) := by
          have hψ₀_mul : 1 ≤ |(q : ℝ)| * ‖((ψ₀ δ_F : L) : ℂ)‖ * ‖((ψ₀ u_F : L) : ℂ)‖ := by
            have h1 : ((ψ₀ ((q : ℚ) • (δ_F * u_F)) : L) : ℂ) =
                (q : ℂ) * ((ψ₀ δ_F : L) : ℂ) * ((ψ₀ u_F : L) : ℂ) := by
              change L.val (ψ₀ ((q : ℚ) • (δ_F * u_F))) = _
              rw [Algebra.smul_def, map_mul ψ₀, map_mul ψ₀, AlgHom.commutes, map_mul L.val,
                map_mul L.val]
              have hqC : L.val (algebraMap ℚ L (q : ℚ)) = (q : ℂ) := by simp
              rw [hqC, mul_assoc]; rfl
            rw [h1, norm_mul, norm_mul, Complex.norm_intCast] at hψ₀_norm
            exact hψ₀_norm
          have hδ_le_C : ‖((ψ₀ δ_F : L) : ℂ)‖ ≤ C_δ := by
            have h1 : ‖((ψ₀ δ_F : L) : ℂ)‖ ≤ ∑ ψ : F →ₐ[ℚ] L, ‖((ψ δ_F : L) : ℂ)‖ :=
              Finset.single_le_sum (f := fun ψ : F →ₐ[ℚ] L ↦ ‖((ψ δ_F : L) : ℂ)‖)
                (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ψ₀)
            linarith
          have hu_le_sup : ‖((ψ₀ u_F : L) : ℂ)‖ ≤
              ⨆ k : Fin m, ‖((τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ := by
            have h1 : ‖((ψ₀ u_F : L) : ℂ)‖ =
                ‖((τ (e₀ k₀).1 ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ := by
              rw [hk₀_eq, hφ_eq u hu_in, hτ_apply ψ₀ u_F]
            rw [h1]
            exact le_ciSup (f := fun k : Fin m ↦
              ‖((τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) (Finite.bddAbove_range _) k₀
          calc (1 : ℝ) ≤ (|(q : ℝ)| * ‖((ψ₀ δ_F : L) : ℂ)‖) * ‖((ψ₀ u_F : L) : ℂ)‖ := hψ₀_mul
            _ ≤ (|(q : ℝ)| * C_δ) *
                  (⨆ k : Fin m, ‖((τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hδ_le_C (abs_nonneg _)) hu_le_sup
                  (norm_nonneg _) (mul_nonneg (abs_nonneg _) hC_δ_pos.le)
        exact Or.inr (Or.inr (Or.inr ⟨hgt1, hpos, hlt, hdiff_eq, hsup_ge, hvan⟩))

private lemma corvajaZannier_proper_subspace_finite {d : ℕ} (hd : 1 ≤ d)
    {Γ : Subgroup ℝˣ} (hΓ : Γ.FG) (halgΓ : ∀ u ∈ Γ, IsAlgebraic ℚ ((u : ℝˣ) : ℝ))
    {δ : ℝ} (hδ₀ : δ ≠ 0) (hδalg : IsAlgebraic ℚ δ) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (F : IntermediateField ℚ ℝ) [NumberField F] (hF_deg : Module.finrank ℚ F = d)
    (L : IntermediateField ℚ ℂ)
    (ι_F : F →ₐ[ℚ] L) (hι_F : ∀ x : F, ((ι_F x : L) : ℂ) = (x : ℝ))
    (δ_L : L) (hδ_L_coe : ((δ_L : L) : ℂ) = (δ : ℝ))
    (e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] L))
    (τ : (F →ₐ[ℚ] L) → (L ≃ₐ[ℚ] L))
    (hτ_apply : ∀ ψ : F →ₐ[ℚ] L, ∀ x : F, τ ψ (ι_F x) = ψ x)
    (htrace_F : ∀ x : F, algebraMap ℚ L (Algebra.trace ℚ F x) = ∑ ψ : F →ₐ[ℚ] L, ψ x)
    (hpisot_F : ∀ x : F, IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ → 1 < |(x : ℝ)| →
      (∃ p : ℤ, Algebra.trace ℚ F x = (p : ℚ)) → ¬ IsPseudoPisot (x : ℝ) →
      ∃ ψ : F →ₐ[ℚ] L, ψ ≠ ι_F ∧ 1 ≤ ‖((ψ x : L) : ℂ)‖)
    (φ_Γ : Γ →* Lˣ)
    (hφ_eq : ∀ u : Γ, ∀ huF : ((u : ℝˣ) : ℝ) ∈ F,
      ((φ_Γ u : Lˣ) : L) = ι_F ⟨((u : ℝˣ) : ℝ), huF⟩)
    (hsmall_height_pairs : ∀ B : ℝ, (CZSmallSet d Γ δ ε B).Finite)
    (hvanish_subsum_fin : ∀ {m : ℕ} (ψ : Fin m → (F →ₐ[ℚ] L)), Function.Injective ψ →
      ∀ (a : Fin m → L), (∀ k, a k ≠ 0) → (CZVanishSet d Γ δ ε F L τ φ_Γ ψ a).Finite)
    (hlinform_bound_fin : ∀ {m : ℕ}, 1 ≤ m → ∀ (ψ : Fin m → (F →ₐ[ℚ] L))
      (a : Fin m → L), (∀ k, a k ≠ 0) → ∀ {C : ℝ}, 0 < C →
        (CZLinFormSet d Γ δ ε F L τ φ_Γ ψ a C).Finite)
    (ih : CZIndHyp d)
    (W : Submodule ℚ (Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) → ℚ)) (hW : W ≠ ⊤) :
    {p : ℤ × Γ |
      ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = F ∧
      1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
      ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      0 < Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
        NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) * |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
      ∀ huF : ((p.2 : ℝˣ) : ℝ) ∈ F,
        (fun k : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦
          match k with
          | none => (round (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) : ℚ)
          | some j =>
              (NumberField.integralBasis F).repr ((p.1 : ℚ) • (⟨((p.2 : ℝˣ) : ℝ), huF⟩ : F)) j) ∈
          W}.Finite := by
  classical
  let ι_idx := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let b : Basis ι_idx ℚ F := NumberField.integralBasis F
  obtain ⟨c, hc_ne, hcW⟩ := PaperLib.Submodule.exists_ne_zero_sum_mul_eq_zero_of_ne_top hW
  let β : F := ∑ j : ι_idx, c (some j) • b.traceDual j
  have hβ_trace (y : F) : Algebra.trace ℚ F (β * y) = ∑ j : ι_idx, c (some j) * b.repr y j := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [β, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_smul,
      smul_eq_mul, Module.Basis.trace_traceDual_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hrel_trace (q : ℤ) (u : Γ) (huF : ((u : ℝˣ) : ℝ) ∈ F)
      (hxW : (fun k : Option ι_idx ↦
        match k with
        | none => (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ)
        | some j => b.repr ((q : ℚ) • (⟨((u : ℝˣ) : ℝ), huF⟩ : F)) j) ∈ W) :
      c none * (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ) +
        (q : ℚ) * Algebra.trace ℚ F (β * ⟨((u : ℝˣ) : ℝ), huF⟩) = 0 := by
    have hsum := hcW _ hxW
    rw [Fintype.sum_option] at hsum
    have h1 : (∑ j : ι_idx, c (some j) * b.repr ((q : ℚ) • (⟨((u : ℝˣ) : ℝ), huF⟩ : F)) j) =
        (q : ℚ) * Algebra.trace ℚ F (β * ⟨((u : ℝˣ) : ℝ), huF⟩) := by
      rw [hβ_trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    linarith
  by_cases hc0 : c none = 0
  · have hβ_ne : β ≠ 0 := by
      intro hβ0
      apply hc_ne
      ext k
      cases k with
      | none => exact hc0
      | some j =>
        have hj := congrArg (fun z : F ↦ b.traceDual.repr z j) hβ0
        simpa [β, Finsupp.single_apply] using hj
    let I₀ : Finset (F →ₐ[ℚ] L) := Finset.univ.filter fun ψ : F →ₐ[ℚ] L ↦ ψ β ≠ 0
    have hI₀_ne : I₀.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ ψ : F →ₐ[ℚ] L, ψ β = 0 := fun ψ ↦ by
        by_contra hne
        exact Finset.notMem_empty ψ (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hne⟩)
      have htr0 : Algebra.trace ℚ F (β * β⁻¹) = 0 := by
        apply (algebraMap ℚ L).injective
        rw [map_zero, htrace_F]
        refine Finset.sum_eq_zero fun ψ _ ↦ ?_
        rw [map_mul, hall0 ψ, zero_mul]
      rw [mul_inv_cancel₀ hβ_ne, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, hF_deg,
        nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at htr0
      omega
    let m : ℕ := I₀.card
    let e₀ : Fin m ≃ I₀ := I₀.equivFin.symm
    refine (hvanish_subsum_fin (fun k : Fin m ↦ (e₀ k).1)
      (fun k₁ k₂ h ↦ e₀.injective (Subtype.ext h))
      (fun k : Fin m ↦ (e₀ k).1 β)
      (fun k ↦ (Finset.mem_filter.mp (e₀ k).2).2)).subset ?_
    rintro ⟨q, u⟩ ⟨huF, hgt1, hnotpp, hpos, hlt, hxW⟩
    have hu_in : ((u : ℝˣ) : ℝ) ∈ F :=
      huF ▸ IntermediateField.mem_adjoin_simple_self ℚ ((u : ℝˣ) : ℝ)
    let u_F : F := ⟨((u : ℝˣ) : ℝ), hu_in⟩
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hgt1; linarith
    have htr_zero : Algebra.trace ℚ F (β * u_F) = 0 := by
      have h1 := hrel_trace q u hu_in (by convert hxW hu_in using 1; funext k; cases k <;> rfl)
      rw [hc0, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hq0)
    have hsum_L : ∑ k : Fin m, ((e₀ k).1 β) * τ (e₀ k).1 ((φ_Γ u : Lˣ) : L) = 0 := by
      have h1 : (∑ ψ : F →ₐ[ℚ] L, ψ β * ψ u_F) = 0 := by
        rw [← Finset.sum_congr rfl (fun ψ _ ↦ map_mul ψ β u_F), ← htrace_F, htr_zero, map_zero]
      have h2 : ∑ ψ ∈ I₀, ψ β * ψ u_F = 0 := by
        rw [← h1]
        refine Finset.sum_subset (Finset.subset_univ I₀) fun ψ _ hψ ↦ ?_
        have hψ0 : ψ β = 0 := by
          by_contra hne
          exact hψ (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hne⟩)
        simp [hψ0]
      rw [← Finset.sum_coe_sort I₀ (fun ψ ↦ ψ β * ψ u_F), ← Equiv.sum_comp e₀] at h2
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h2
      congr 1
      rw [hφ_eq u hu_in]
      exact hτ_apply (e₀ k).1 u_F
    exact ⟨huF, hgt1, hnotpp, hpos, hlt, Finset.univ,
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Finset.card_pos.mpr hI₀_ne⟩⟩, hsum_L⟩
  · let γ : F := (-c none)⁻¹ • β
    have htr_γ (q : ℤ) (u : Γ) (huF : ((u : ℝˣ) : ℝ) ∈ F)
        (hxW : (fun k : Option ι_idx ↦
          match k with
          | none => (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ)
          | some j => b.repr ((q : ℚ) • (⟨((u : ℝˣ) : ℝ), huF⟩ : F)) j) ∈ W) :
        (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ) =
          (q : ℚ) * Algebra.trace ℚ F (γ * ⟨((u : ℝˣ) : ℝ), huF⟩) := by
      have h1 := hrel_trace q u huF hxW
      have h2 : Algebra.trace ℚ F (γ * ⟨((u : ℝˣ) : ℝ), huF⟩) =
          (-c none)⁻¹ * Algebra.trace ℚ F (β * ⟨((u : ℝˣ) : ℝ), huF⟩) := by
        dsimp only [γ]; rw [smul_mul_assoc, map_smul, smul_eq_mul]
      rw [h2]
      have hc_neg : -c none ≠ 0 := neg_ne_zero.mpr hc0
      calc (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ)
          = (-c none)⁻¹ * ((-c none) * (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ)) := by
            field_simp [hc_neg]
        _ = (-c none)⁻¹ * ((q : ℚ) * Algebra.trace ℚ F (β * ⟨((u : ℝˣ) : ℝ), huF⟩)) := by
            congr 1; linarith
        _ = (q : ℚ) * ((-c none)⁻¹ * Algebra.trace ℚ F (β * ⟨((u : ℝˣ) : ℝ), huF⟩)) := by ring
    by_cases hγ_zero : γ = 0
    · refine Set.finite_empty.subset ?_
      rintro ⟨q, u⟩ ⟨huF, hgt1, _, _, _, hxW⟩
      have hu_in : ((u : ℝˣ) : ℝ) ∈ F :=
        huF ▸ IntermediateField.mem_adjoin_simple_self ℚ ((u : ℝˣ) : ℝ)
      have hp0 : (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ) = 0 := by
        rw [htr_γ q u hu_in (by convert hxW hu_in using 1; funext k; cases k <;> rfl),
          hγ_zero, zero_mul, map_zero, mul_zero]
      have hp0_int : round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) = 0 := Int.cast_eq_zero.mp hp0
      have hhalf := Real.distInt_le_half (δ * (q : ℝ) * ((u : ℝˣ) : ℝ))
      rw [Real.distInt_def, hp0_int, Int.cast_zero, sub_zero] at hhalf
      linarith
    by_cases hγ_eq : ι_F γ = δ_L
    · have hδ_in_F : δ ∈ F := by
        have h1 : ((ι_F γ : L) : ℂ) = (δ_L : ℂ) := congrArg Subtype.val hγ_eq
        rw [hι_F γ, hδ_L_coe, Complex.ofReal_inj] at h1
        exact h1 ▸ γ.2
      have hγ_is_δ : γ = ⟨δ, hδ_in_F⟩ := Subtype.ext (by
        have h1 : ((ι_F γ : L) : ℂ) = (δ_L : ℂ) := congrArg Subtype.val hγ_eq
        rw [hι_F γ, hδ_L_coe, Complex.ofReal_inj] at h1
        exact h1)
      refine (corvajaZannier_subspace_eq_delta hd hΓ halgΓ hδ₀ hδalg hε hε_half F hF_deg L ι_F
        hι_F e τ hτ_apply htrace_F hpisot_F φ_Γ hφ_eq hsmall_height_pairs hvanish_subsum_fin
        hlinform_bound_fin ih hδ_in_F).subset ?_
      rintro ⟨q, u⟩ ⟨huF, hgt1, hnotpp, hpos, hlt, hxW⟩
      refine ⟨huF, hgt1, hnotpp, hpos, hlt, fun hu_in ↦ ?_⟩
      rw [← hγ_is_δ]
      exact htr_γ q u hu_in (by convert hxW hu_in using 1; funext k; cases k <;> rfl)
    · have : Nonempty (F →ₐ[ℚ] L) := ⟨ι_F⟩
      let m : ℕ := Fintype.card (F →ₐ[ℚ] L)
      have hm_pos : 1 ≤ m := Fintype.card_pos
      let e₀ : Fin m ≃ (F →ₐ[ℚ] L) := (Fintype.equivFin (F →ₐ[ℚ] L)).symm
      let a_sub : Fin m → L := fun k ↦ if e₀ k = ι_F then δ_L - ι_F γ else -(e₀ k) γ
      have ha_sub : ∀ k : Fin m, a_sub k ≠ 0 := fun k ↦ by
        dsimp only [a_sub]
        split_ifs with hk
        · exact sub_ne_zero.mpr (Ne.symm hγ_eq)
        · exact neg_ne_zero.mpr ((map_ne_zero_iff _ (e₀ k).injective).mpr hγ_zero)
      let C_B1 : ℝ := |δ| + 1
      have hC_B1_pos : 0 < C_B1 := by positivity
      refine ((hvanish_subsum_fin e₀ e₀.injective a_sub ha_sub).union
        (hlinform_bound_fin hm_pos e₀ a_sub ha_sub hC_B1_pos)).subset ?_
      rintro ⟨q, u⟩ ⟨huF, hgt1, hnotpp, hpos, hlt, hxW⟩
      by_cases hvan : ∃ J : Finset (Fin m), J.Nonempty ∧
          ∑ k ∈ J, a_sub k * τ (e₀ k) ((φ_Γ u : Lˣ) : L) = 0
      · exact Or.inl ⟨huF, hgt1, hnotpp, hpos, hlt, hvan⟩
      · push Not at hvan
        have hu_in : ((u : ℝˣ) : ℝ) ∈ F :=
          huF ▸ IntermediateField.mem_adjoin_simple_self ℚ ((u : ℝˣ) : ℝ)
        let u_F : F := ⟨((u : ℝˣ) : ℝ), hu_in⟩
        have hp_eq : (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ) =
            (q : ℚ) * Algebra.trace ℚ F (γ * u_F) :=
          htr_γ q u hu_in (by convert hxW hu_in using 1; funext k; cases k <;> rfl)
        have hdiff_eq :
            |(round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) - δ * (q : ℝ) * ((u : ℝˣ) : ℝ)| =
              |(q : ℝ)| *
                ‖∑ k : Fin m, ((a_sub k * τ (e₀ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ := by
          have hsum_all :
              ((algebraMap ℚ L (Algebra.trace ℚ F (γ * u_F)) : L) : ℂ) =
                ∑ k : Fin m, ((e₀ k (γ * u_F) : L) : ℂ) := by
            have h1 := congrArg L.val (htrace_F (γ * u_F))
            rw [← Equiv.sum_comp e₀, map_sum L.val] at h1
            exact h1
          have hδu_term : ((δ * (q : ℝ) * ((u : ℝˣ) : ℝ) : ℝ) : ℂ) =
              (q : ℂ) * ∑ k : Fin m,
                (if e₀ k = ι_F then ((δ_L * ι_F u_F : L) : ℂ) else 0) := by
            have h_ite : (∑ k : Fin m, if e₀ k = ι_F then ((δ_L * ι_F u_F : L) : ℂ) else 0) =
                ((δ_L * ι_F u_F : L) : ℂ) := by
              simp [← Equiv.eq_symm_apply]
            rw [h_ite]
            change ((δ * (q : ℝ) * ((u : ℝˣ) : ℝ) : ℝ) : ℂ) = (q : ℂ) * L.val (δ_L * ι_F u_F)
            rw [map_mul L.val]
            change ((δ * (q : ℝ) * ((u : ℝˣ) : ℝ) : ℝ) : ℂ) =
              (q : ℂ) * (((δ_L : L) : ℂ) * ((ι_F u_F : L) : ℂ))
            rw [hδ_L_coe, hι_F u_F]
            push_cast; ring
          have hsub_C :
              ((round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) : ℂ) -
                ((δ * (q : ℝ) * ((u : ℝˣ) : ℝ) : ℝ) : ℂ) =
                -(q : ℂ) * ∑ k : Fin m,
                  ((a_sub k * τ (e₀ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ) := by
            have hp_C : ((round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) : ℂ) =
                (q : ℂ) * ((algebraMap ℚ L (Algebra.trace ℚ F (γ * u_F)) : L) : ℂ) := by
              have h1 : (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) =
                  (q : ℝ) * (Algebra.trace ℚ F (γ * u_F) : ℝ) := by exact_mod_cast hp_eq
              rw [h1]; simp
            rw [hp_C, hsum_all, hδu_term, ← mul_sub, ← Finset.sum_sub_distrib, neg_mul,
              ← mul_neg, ← Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hτ_u : τ (e₀ k) ((φ_Γ u : Lˣ) : L) = e₀ k u_F := by
              rw [hφ_eq u hu_in]; exact hτ_apply (e₀ k) u_F
            rw [hτ_u, map_mul (e₀ k)]
            dsimp only [a_sub]
            split_ifs with hk
            · rw [hk]
              change L.val (ι_F γ * ι_F u_F) - L.val (δ_L * ι_F u_F) =
                -L.val ((δ_L - ι_F γ) * ι_F u_F)
              rw [map_mul L.val, map_mul L.val, map_mul L.val, map_sub L.val]; ring
            · change L.val (e₀ k γ * e₀ k u_F) - 0 = -L.val (-(e₀ k γ) * e₀ k u_F)
              rw [sub_zero, neg_mul, map_neg, neg_neg]
          have hnorm_C := congrArg norm hsub_C
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg,
            Complex.norm_intCast] at hnorm_C
          exact hnorm_C
        let k₀ : Fin m := e₀.symm ι_F
        have hk₀_eq : e₀ k₀ = ι_F := Equiv.apply_symm_apply e₀ ι_F
        have hsup_ge : 1 ≤ |(q : ℝ)| * C_B1 *
            (⨆ k : Fin m, ‖((τ (e₀ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) := by
          have hu_norm : |((u : ℝˣ) : ℝ)| =
              ‖((τ (e₀ k₀) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ := by
            rw [hk₀_eq, hφ_eq u hu_in, hτ_apply ι_F u_F, hι_F u_F, Complex.norm_real,
              Real.norm_eq_abs]
          have hu_le_sup : |((u : ℝˣ) : ℝ)| ≤
              ⨆ k : Fin m, ‖((τ (e₀ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ := by
            rw [hu_norm]
            exact le_ciSup (f := fun k : Fin m ↦
              ‖((τ (e₀ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) (Finite.bddAbove_range _) k₀
          have hgt1' : 1 ≤ (|(q : ℝ)| * |δ|) * |((u : ℝˣ) : ℝ)| := by
            rw [abs_mul, abs_mul] at hgt1
            linarith
          calc (1 : ℝ) ≤ (|(q : ℝ)| * |δ|) * |((u : ℝˣ) : ℝ)| := hgt1'
            _ ≤ (|(q : ℝ)| * C_B1) *
                  (⨆ k : Fin m, ‖((τ (e₀ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
                  (abs_nonneg _)) hu_le_sup (abs_nonneg _)
                  (mul_nonneg (abs_nonneg _) hC_B1_pos.le)
        exact Or.inr ⟨hgt1, hpos, hlt, hdiff_eq, hsup_ge, hvan⟩

private lemma finite_corvajaZannier_of_finrank_eq :
    ∀ d : ℕ, 1 ≤ d →
      ∀ {Γ : Subgroup ℝˣ}, Γ.FG → (∀ u ∈ Γ, IsAlgebraic ℚ ((u : ℝˣ) : ℝ)) →
        ∀ {δ : ℝ}, δ ≠ 0 → IsAlgebraic ℚ δ →
          ∀ {ε : ℝ}, 0 < ε →
            {p : ℤ × Γ |
              Module.finrank ℚ ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = d ∧
              1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
              ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
              0 < Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
              Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
                NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
                  |(p.1 : ℝ)| ^ (-(d : ℝ) - ε)}.Finite := by
  intro d
  induction d using Nat.strong_induction_on with | ind d ih =>
    intro hd Γ hΓ halgΓ δ hδ₀ hδalg ε hε
    classical
    wlog hε_half : ε ≤ 1 / 2 generalizing ε
    · push Not at hε_half
      have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
      refine (this hhalf_pos le_rfl).subset ?_
      rintro ⟨q, u⟩ ⟨hdeg, hgt1, hnotpp, hpos, hlt⟩
      refine ⟨hdeg, hgt1, hnotpp, hpos, hlt.trans_le ?_⟩
      have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hgt1; linarith
      have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
      have hH_ge : 1 ≤ NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
        NumberField.one_le_absMulHeight₁ _
      exact mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le hH_ge (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hq_ge (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (zero_le_one.trans hH_ge) _)
    obtain ⟨G, hG_clos, hG_fin⟩ := (Subgroup.fg_iff Γ).mp hΓ
    let S_gen : Set ℝ := insert δ ((fun g : ℝˣ ↦ (g : ℝ)) '' G)
    have hS_gen_fin : S_gen.Finite := (hG_fin.image _).insert δ
    have hS_gen_int : ∀ x ∈ S_gen, IsIntegral ℚ x := by
      intro x hx
      rcases hx with rfl | ⟨g, hgG, rfl⟩
      · exact hδalg.isIntegral
      · exact (halgΓ g (hG_clos ▸ Subgroup.subset_closure hgG)).isIntegral
    let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S_gen
    have : Finite S_gen := hS_gen_fin.to_subtype
    have hK₀_fin : FiniteDimensional ℚ K₀ :=
      IntermediateField.finiteDimensional_adjoin fun x hx ↦ hS_gen_int x hx
    have hδ_K₀ : δ ∈ K₀ := IntermediateField.subset_adjoin ℚ S_gen (Set.mem_insert δ _)
    have hu_K₀_all : ∀ u ∈ Γ, ((u : ℝˣ) : ℝ) ∈ K₀ := by
      intro u hu
      rw [← hG_clos] at hu
      induction hu using Subgroup.closure_induction with
      | mem g hg =>
        exact IntermediateField.subset_adjoin ℚ S_gen (Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩)
      | one => exact K₀.one_mem
      | mul x y _ _ ihx ihy => exact K₀.mul_mem ihx ihy
      | inv x _ ihx => simpa [Units.val_inv_eq_inv_val] using K₀.inv_mem ihx
    have hu_K₀ (u : Γ) : ((u : ℝˣ) : ℝ) ∈ K₀ := hu_K₀_all u.1 u.2
    obtain ⟨L, hL_fin, hL_gal, ι_K₀, hι_K₀, hSub_fin⟩ :=
      PaperLib.IntermediateField.exists_galois_closure_of_finiteDimensional K₀
    have : NumberField L := {}
    let Subfields : Set (IntermediateField ℚ ℝ) :=
      {F : IntermediateField ℚ ℝ | F ≤ K₀ ∧ Module.finrank ℚ F = d}
    have hSubfields_fin : Subfields.Finite := hSub_fin.subset fun _ h ↦ h.1
    have hfiber : ∀ F ∈ Subfields,
        {p : ℤ × Γ |
          ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = F ∧
          1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
          ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
          0 < Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
          Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
            NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
              |(p.1 : ℝ)| ^ (-(d : ℝ) - ε)}.Finite := by
      rintro F ⟨hF_le, hF_deg⟩
      have : FiniteDimensional ℚ F :=
        Module.Finite.of_injective (IntermediateField.inclusion hF_le).toLinearMap
          (IntermediateField.inclusion hF_le).injective
      have : NumberField F := {}
      let ι_F : F →ₐ[ℚ] L :=
        { toFun := fun x ↦ ι_K₀ ⟨x.1, hF_le x.2⟩
          map_one' := Subtype.ext (by simp [hι_K₀])
          map_mul' := fun x y ↦ Subtype.ext (by simp [hι_K₀])
          map_zero' := Subtype.ext (by simp [hι_K₀])
          map_add' := fun x y ↦ Subtype.ext (by simp [hι_K₀])
          commutes' := fun r ↦ Subtype.ext (by simp [hι_K₀]) }
      let δ_L : L := ι_K₀ ⟨δ, hδ_K₀⟩
      have hδ_L_coe : ((δ_L : L) : ℂ) = (δ : ℝ) := hι_K₀ ⟨δ, hδ_K₀⟩
      let ι_idx := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
      obtain ⟨e, τ, M_inv, hτ_apply, htrace_F, hnorm_F, hcoord_F, hli_F, hpisot_F⟩ :=
        PaperLib.IntermediateField.exists_embeddings_matrix_and_extensions F L ι_F
          (fun x ↦ hι_K₀ ⟨x.1, hF_le x.2⟩)
      let φ_Γ : Γ →* Lˣ :=
        { toFun := fun u ↦ Units.mk0 (ι_K₀ ⟨((u : ℝˣ) : ℝ), hu_K₀ u⟩)
            (fun h0 ↦ (u : ℝˣ).ne_zero (Complex.ofReal_eq_zero.mp
              ((hι_K₀ ⟨((u : ℝˣ) : ℝ), hu_K₀ u⟩).symm.trans (congrArg Subtype.val h0))))
          map_one' := Units.ext (Subtype.ext (by simp [hι_K₀]))
          map_mul' := fun u₁ u₂ ↦ Units.ext (Subtype.ext (by simp [hι_K₀])) }
      let Γ_L : Subgroup Lˣ := φ_Γ.range
      have hΓ_L_fg : Γ_L.FG := by
        have : Group.FG Γ := hΓ
        exact Group.fg_of_surjective φ_Γ.rangeRestrict_surjective
      have hsupp_gen (x : Lˣ) :
          {𝔓 : HeightOneSpectrum (𝓞 L) | FinitePlace.mk 𝔓 (x : L) ≠ 1}.Finite :=
        ((FinitePlace.hasFiniteMulSupport x.ne_zero).preimage
          (FinitePlace.equivHeightOneSpectrum (K := L)).symm.injective.injOn).subset
          fun 𝔓 h ↦ by simpa [FinitePlace.equivHeightOneSpectrum_symm_apply] using h
      let S_Γ : Finset (HeightOneSpectrum (𝓞 L)) :=
        (hG_fin.toFinset.attach ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).biUnion fun p ↦
          let gL : Lˣ := Units.mk0 (ι_K₀ ⟨(p.1.1 : ℝ),
            IntermediateField.subset_adjoin ℚ S_gen (Set.mem_insert_of_mem _
              ⟨p.1.1, hG_fin.mem_toFinset.mp p.1.2, rfl⟩)⟩)
            (fun h0 ↦ p.1.1.ne_zero (Complex.ofReal_eq_zero.mp
              ((hι_K₀ _).symm.trans (congrArg Subtype.val h0))))
          (hsupp_gen (Units.map p.2.toMonoidHom gL)).toFinset
      have hS_Γ : ∀ u_L ∈ Γ_L, ∀ σ : L ≃ₐ[ℚ] L,
          Units.map σ.toMonoidHom u_L ∈ (S_Γ : Set (HeightOneSpectrum (𝓞 L))).unit L := by
        have hmem : ∀ x (hx : x ∈ Subgroup.closure G), ∀ σ : L ≃ₐ[ℚ] L,
            Units.map σ.toMonoidHom (φ_Γ ⟨x, hG_clos ▸ hx⟩) ∈
              (S_Γ : Set (HeightOneSpectrum (𝓞 L))).unit L := by
          intro x hx
          induction hx using Subgroup.closure_induction with
          | mem g hg =>
            intro σ
            rw [Set.mem_unit_iff_finitePlace]
            intro 𝔓 h𝔓
            by_contra hne
            exact h𝔓 (Finset.mem_biUnion.mpr ⟨(⟨g, hG_fin.mem_toFinset.mpr hg⟩, σ),
              Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ σ⟩,
              (hsupp_gen _).mem_toFinset.mpr hne⟩)
          | one =>
            intro σ
            have h1 : φ_Γ ⟨1, hG_clos ▸ Subgroup.one_mem _⟩ = 1 := φ_Γ.map_one
            rw [h1, map_one]
            exact Subgroup.one_mem _
          | mul x y hx hy ihx ihy =>
            intro σ
            have hmul : φ_Γ ⟨x * y, hG_clos ▸ Subgroup.mul_mem _ hx hy⟩ =
                φ_Γ ⟨x, hG_clos ▸ hx⟩ * φ_Γ ⟨y, hG_clos ▸ hy⟩ :=
              φ_Γ.map_mul ⟨x, hG_clos ▸ hx⟩ ⟨y, hG_clos ▸ hy⟩
            rw [hmul, map_mul]
            exact Subgroup.mul_mem _ (ihx σ) (ihy σ)
          | inv x hx ihx =>
            intro σ
            have hinv : φ_Γ ⟨x⁻¹, hG_clos ▸ Subgroup.inv_mem _ hx⟩ =
                (φ_Γ ⟨x, hG_clos ▸ hx⟩)⁻¹ :=
              φ_Γ.map_inv ⟨x, hG_clos ▸ hx⟩
            rw [hinv, map_inv]
            exact Subgroup.inv_mem _ (ihx σ)
        rintro _ ⟨⟨u, hu⟩, rfl⟩ σ
        exact hmem u (hG_clos.symm ▸ hu) σ
      have hsupp_M (j k : ι_idx) :
          {𝔓 : HeightOneSpectrum (𝓞 L) |
            M_inv j k ≠ 0 ∧ FinitePlace.mk 𝔓 (M_inv j k) ≠ 1}.Finite := by
        by_cases h0 : M_inv j k = 0
        · simp [h0]
        · exact ((FinitePlace.hasFiniteMulSupport h0).preimage
            (FinitePlace.equivHeightOneSpectrum (K := L)).symm.injective.injOn).subset
            fun 𝔓 h ↦ by simpa [FinitePlace.equivHeightOneSpectrum_symm_apply] using h.2
      let S_M : Finset (HeightOneSpectrum (𝓞 L)) :=
        (Finset.univ ×ˢ Finset.univ).biUnion fun p : ι_idx × ι_idx ↦ (hsupp_M p.1 p.2).toFinset
      let S_L : Finset (HeightOneSpectrum (𝓞 L)) := S_Γ ∪ S_M
      have hS_L_of_Γ : ∀ {x : Lˣ}, x ∈ (S_Γ : Set (HeightOneSpectrum (𝓞 L))).unit L →
          x ∈ (S_L : Set (HeightOneSpectrum (𝓞 L))).unit L := fun hx ↦
        (Set.mem_unit_iff_finitePlace _ _).mpr fun 𝔓 h𝔓 ↦
          (Set.mem_unit_iff_finitePlace _ _).mp hx 𝔓 fun h ↦ h𝔓 (Finset.mem_union_left _ h)
      have hS_M : ∀ j k, ∀ 𝔓 ∉ S_L, M_inv j k = 0 ∨ FinitePlace.mk 𝔓 (M_inv j k) = 1 := by
        intro j k 𝔓 h𝔓
        by_cases hM0 : M_inv j k = 0
        · exact Or.inl hM0
        · right
          by_contra hne
          exact h𝔓 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(j, k), Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ k⟩,
              (hsupp_M j k).mem_toFinset.mpr ⟨hM0, hne⟩⟩))
      have hconj_sUnit (u : Γ) (huF : ((u : ℝˣ) : ℝ) ∈ F) (ψ : F →ₐ[ℚ] L) :
          Units.map ψ.toRingHom.toMonoidHom (Units.mk0 ⟨((u : ℝˣ) : ℝ), huF⟩
            (fun h0 ↦ (u : ℝˣ).ne_zero (congrArg Subtype.val h0))) ∈
            (S_L : Set (HeightOneSpectrum (𝓞 L))).unit L := by
        have h1 := hS_Γ (φ_Γ u) ⟨u, rfl⟩ (τ ψ)
        have heq : Units.map (τ ψ).toMonoidHom (φ_Γ u) =
            Units.map ψ.toRingHom.toMonoidHom (Units.mk0 ⟨((u : ℝˣ) : ℝ), huF⟩
              (fun h0 ↦ (u : ℝˣ).ne_zero (congrArg Subtype.val h0))) :=
          Units.ext (hτ_apply ψ ⟨((u : ℝˣ) : ℝ), huF⟩)
        rw [← heq]
        exact hS_L_of_Γ h1
      have hconj_height (u : Γ) (huF : ((u : ℝˣ) : ℝ) ∈ F) (ψ : F →ₐ[ℚ] L) :
          NumberField.absMulHeight₁ (ψ ⟨((u : ℝˣ) : ℝ), huF⟩ : L) =
            NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := by
        have h1 : (ψ ⟨((u : ℝˣ) : ℝ), huF⟩ : L) =
            (τ ψ).toRingEquiv.toRingHom (ι_K₀ ⟨((u : ℝˣ) : ℝ), hu_K₀ u⟩) :=
          (hτ_apply ψ ⟨((u : ℝˣ) : ℝ), huF⟩).symm
        rw [h1, NumberField.absMulHeight₁_map (τ ψ).toRingEquiv.toRingHom,
          ← NumberField.absMulHeight₁_map L.val.toRingHom (ι_K₀ ⟨((u : ℝˣ) : ℝ), hu_K₀ u⟩)]
        change NumberField.absMulHeight₁ ((ι_K₀ ⟨((u : ℝˣ) : ℝ), hu_K₀ u⟩ : L) : ℂ) = _
        rw [hι_K₀]
        exact NumberField.absMulHeight₁_map Complex.ofRealHom ((u : ℝˣ) : ℝ)
      obtain ⟨B_step1, T, hT_prop, hT_step1⟩ :=
        PaperLib.IntermediateField.exists_subspaces_finset_of_corvajaZannier hd F hF_deg L ι_F
          (fun x ↦ hι_K₀ ⟨x.1, hF_le x.2⟩) δ_L hδ_L_coe S_L e M_inv hnorm_F hcoord_F
          (fun c ↦ by convert hli_F c using 1; funext k; cases k <;> rfl)
          hS_M hconj_sUnit hconj_height hε
      have hfixed_u (u : Γ) :
          {q : ℤ |
            1 < |δ * (q : ℝ) * ((u : ℝˣ) : ℝ)| ∧
            0 < Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) ∧
            Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) <
              NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
                |(q : ℝ)| ^ (-(d : ℝ) - ε)}.Finite := by
        have hξ : IsAlgebraic ℚ (δ * ((u : ℝˣ) : ℝ)) := hδalg.mul (halgΓ u.1 u.2)
        refine (PaperLib.Real.finite_int_distInt_mul_lt hξ hε).subset ?_
        rintro q ⟨hgt1, hpos, hlt⟩
        have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hgt1; linarith
        have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
        have hH_ge : 1 ≤ NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
          NumberField.one_le_absMulHeight₁ _
        have hmul_eq : (q : ℝ) * (δ * ((u : ℝˣ) : ℝ)) = δ * (q : ℝ) * ((u : ℝˣ) : ℝ) := by ring
        refine ⟨hq0, hmul_eq ▸ hpos, (hmul_eq ▸ hlt).trans_le ?_⟩
        calc NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) * |(q : ℝ)| ^ (-(d : ℝ) - ε)
            ≤ 1 * |(q : ℝ)| ^ (-1 - ε) := by
              refine mul_le_mul
                (Real.rpow_le_one_of_one_le_of_nonpos hH_ge (by linarith))
                (Real.rpow_le_rpow_of_exponent_le hq_ge (by
                  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  linarith))
                (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one
          _ = |(q : ℝ)| ^ (-1 - ε) := one_mul _
      have hsmall_height_pairs (B : ℝ) : (CZSmallSet d Γ δ ε B).Finite := by
        have hsmall_u : {u : Γ | NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ≤ B}.Finite := by
          have hfinK₀ :
              {x : K₀ | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ Module.finrank ℚ K₀ ∧
                NumberField.absMulHeight₁ x ≤ B}.Finite :=
            TauCeti.finite_setOf_absMulHeight₁_le (Module.finrank ℚ K₀) B
          have hinj : Function.Injective (fun u : Γ ↦ (⟨((u : ℝˣ) : ℝ), hu_K₀ u⟩ : K₀)) :=
            fun u₁ u₂ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))
          refine (hfinK₀.preimage hinj.injOn).subset fun u hu ↦ ?_
          refine ⟨Algebra.IsAlgebraic.isAlgebraic _, minpoly.natDegree_le _, ?_⟩
          rw [← NumberField.absMulHeight₁_map K₀.val.toRingHom]
          exact hu
        refine (hsmall_u.biUnion (t := fun u : Γ ↦
          {p : ℤ × Γ | p.2 = u ∧
            1 < |δ * (p.1 : ℝ) * ((u : ℝˣ) : ℝ)| ∧
            0 < Real.distInt (δ * (p.1 : ℝ) * ((u : ℝˣ) : ℝ)) ∧
            Real.distInt (δ * (p.1 : ℝ) * ((u : ℝˣ) : ℝ)) <
              NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
                |(p.1 : ℝ)| ^ (-(d : ℝ) - ε)}) fun u _ ↦ ?_).subset ?_
        · exact ((hfixed_u u).image (fun q : ℤ ↦ (q, u))).subset
            fun ⟨q, u'⟩ ⟨hu_eq, h1, h2, h3⟩ ↦ ⟨q, ⟨h1, h2, h3⟩, Prod.ext rfl hu_eq.symm⟩
        · rintro ⟨q, u⟩ ⟨h1, h2, h3, hB⟩
          exact Set.mem_iUnion₂.mpr ⟨u, hB, rfl, h1, h2, h3⟩
      have hvanish_subsum_fin {m : ℕ} (ψ : Fin m → (F →ₐ[ℚ] L)) (hψ_inj : Function.Injective ψ)
          (a : Fin m → L) (ha : ∀ k, a k ≠ 0) : (CZVanishSet d Γ δ ε F L τ φ_Γ ψ a).Finite :=
        PaperLib.IntermediateField.finite_of_corvajaZannier_vanish_subsum hd F hF_deg L ι_F S_L
          halgΓ φ_Γ (fun _ _ ↦ rfl) (fun u_L hu_L σ ↦ hS_L_of_Γ (hS_Γ u_L hu_L σ))
          τ hτ_apply hδ₀ hδalg hε hsmall_height_pairs
          (fun d' hd' hd'1 _ hδ'0 hδ'alg _ hε' ↦ ih d' hd' hd'1 hΓ halgΓ hδ'0 hδ'alg hε')
          ψ hψ_inj a ha
      have hφ_inj : Function.Injective (fun u : Γ ↦ (⟨φ_Γ u, ⟨u, rfl⟩⟩ : Γ_L)) := by
        intro u₁ u₂ h
        have h1 : ((φ_Γ u₁ : Lˣ) : L) = ((φ_Γ u₂ : Lˣ) : L) :=
          congrArg (fun x : Γ_L ↦ ((x : Lˣ) : L)) h
        have h2 : ((ι_K₀ ⟨((u₁ : ℝˣ) : ℝ), hu_K₀ u₁⟩ : L) : ℂ) =
            ((ι_K₀ ⟨((u₂ : ℝˣ) : ℝ), hu_K₀ u₂⟩ : L) : ℂ) := congrArg Subtype.val h1
        rw [hι_K₀, hι_K₀, Complex.ofReal_inj] at h2
        exact Subtype.ext (Units.ext h2)
      have hH_φ (u : Γ) : NumberField.absMulHeight₁ ((φ_Γ u : Lˣ) : L) =
          NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := by
        rw [← NumberField.absMulHeight₁_map L.val.toRingHom ((φ_Γ u : Lˣ) : L)]
        change NumberField.absMulHeight₁ ((ι_K₀ ⟨((u : ℝˣ) : ℝ), hu_K₀ u⟩ : L) : ℂ) = _
        rw [hι_K₀]
        exact NumberField.absMulHeight₁_map Complex.ofRealHom ((u : ℝˣ) : ℝ)
      have hlinform_bound_fin {m : ℕ} (hm : 1 ≤ m) (ψ : Fin m → (F →ₐ[ℚ] L))
          (a : Fin m → L) (ha : ∀ k, a k ≠ 0) {C : ℝ} (hC : 0 < C) :
          (CZLinFormSet d Γ δ ε F L τ φ_Γ ψ a C).Finite :=
        PaperLib.IntermediateField.finite_of_corvajaZannier_linearForm_bound hd F L φ_Γ hΓ_L_fg
          hφ_inj hH_φ τ hε hfixed_u hm ψ a ha hC
      refine ((hsmall_height_pairs B_step1).union (T.finite_toSet.biUnion fun W hWT ↦
        corvajaZannier_proper_subspace_finite hd hΓ halgΓ hδ₀ hδalg hε hε_half F hF_deg L ι_F
          (fun x ↦ hι_K₀ ⟨x.1, hF_le x.2⟩) δ_L hδ_L_coe e τ hτ_apply htrace_F hpisot_F φ_Γ
          (fun _ _ ↦ rfl) hsmall_height_pairs (fun ψ hψ a ha ↦ hvanish_subsum_fin ψ hψ a ha)
          (fun hm ψ a ha _ hC ↦ hlinform_bound_fin hm ψ a ha hC) ih W (hT_prop W hWT))).subset ?_
      rintro ⟨q, u⟩ ⟨huF, hgt1, hnotpp, hpos, hlt⟩
      have hu_in : ((u : ℝˣ) : ℝ) ∈ F :=
        huF ▸ IntermediateField.mem_adjoin_simple_self ℚ ((u : ℝˣ) : ℝ)
      rcases hT_step1 q u hu_in hgt1 hpos hlt with hB | ⟨W, hWT, hxW⟩
      · exact Or.inl ⟨hgt1, hpos, hlt, hB⟩
      · right
        refine Set.mem_iUnion₂.mpr ⟨W, Finset.mem_coe.mpr hWT, huF, hgt1, hnotpp, hpos, hlt, ?_⟩
        intro huF'
        convert hxW using 1
        funext k; cases k <;> rfl
    refine (hSubfields_fin.biUnion hfiber).subset ?_
    rintro ⟨q, u⟩ ⟨hdeg, hgt1, hnotpp, hpos, hlt⟩
    refine Set.mem_iUnion₂.mpr ⟨ℚ⟮((u : ℝˣ) : ℝ)⟯,
      ⟨IntermediateField.adjoin_simple_le_iff.mpr (hu_K₀ u), hdeg⟩,
      rfl, hgt1, hnotpp, hpos, hlt⟩

end CorvajaZannierHelpers

namespace PaperLib.DiophantineApproximation

/-- **Corvaja–Zannier Main Theorem**: let `Γ ≤ ℝˣ` be a finitely generated subgroup of real
algebraic numbers, let `δ ∈ ℝˣ` be algebraic over `ℚ`, and let `ε > 0`. Then only finitely many
pairs `(q, u) ∈ ℤ × Γ` satisfy `|δ q u| > 1`, `δ q u` is not pseudo-Pisot, and
`0 < ‖δ q u‖_ℤ < H(u)^(-ε) |q|^(-d - ε)`, where `d = [ℚ(u) : ℚ]`. -/
theorem finite_corvajaZannier {Γ : Subgroup ℝˣ} (hΓ : Γ.FG)
    (halgΓ : ∀ u ∈ Γ, IsAlgebraic ℚ ((u : ℝˣ) : ℝ))
    {δ : ℝ} (hδ₀ : δ ≠ 0) (hδalg : IsAlgebraic ℚ δ) {ε : ℝ} (hε : 0 < ε) :
    {p : ℤ × Γ |
      1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
      ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      0 < Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
        NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
          |(p.1 : ℝ)| ^ (-(Module.finrank ℚ ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ : ℝ) - ε)}.Finite := by
  classical
  obtain ⟨G, hG_clos, hG_fin⟩ := (Subgroup.fg_iff Γ).mp hΓ
  let S_gen : Set ℝ := (fun g : ℝˣ ↦ (g : ℝ)) '' G
  have hS_gen_fin : S_gen.Finite := hG_fin.image _
  have hS_gen_int : ∀ x ∈ S_gen, IsIntegral ℚ x := by
    rintro x ⟨g, hgG, rfl⟩
    exact (halgΓ g (hG_clos ▸ Subgroup.subset_closure hgG)).isIntegral
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S_gen
  have : Finite S_gen := hS_gen_fin.to_subtype
  have hK₀_fin : FiniteDimensional ℚ K₀ :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ hS_gen_int x hx
  have hu_K₀ : ∀ u ∈ Γ, ((u : ℝˣ) : ℝ) ∈ K₀ := by
    intro u hu
    rw [← hG_clos] at hu
    induction hu using Subgroup.closure_induction with
    | mem g hg => exact IntermediateField.subset_adjoin ℚ S_gen ⟨g, hg, rfl⟩
    | one => exact K₀.one_mem
    | mul x y _ _ ihx ihy => exact K₀.mul_mem ihx ihy
    | inv x _ ihx => simpa [Units.val_inv_eq_inv_val] using K₀.inv_mem ihx
  let D : ℕ := Module.finrank ℚ K₀
  refine ((Finset.Icc 1 D).finite_toSet.biUnion fun d hd ↦
    finite_corvajaZannier_of_finrank_eq d (Finset.mem_Icc.mp hd).1 hΓ halgΓ hδ₀ hδalg hε).subset ?_
  rintro ⟨q, u⟩ ⟨hgt1, hnotpp, hpos, hlt⟩
  have hu_le : ℚ⟮((u : ℝˣ) : ℝ)⟯ ≤ K₀ :=
    IntermediateField.adjoin_simple_le_iff.mpr (hu_K₀ u.1 u.2)
  have : FiniteDimensional ℚ ℚ⟮((u : ℝˣ) : ℝ)⟯ :=
    IntermediateField.adjoin.finiteDimensional (halgΓ u.1 u.2).isIntegral
  have hd_pos : 1 ≤ Module.finrank ℚ ℚ⟮((u : ℝˣ) : ℝ)⟯ := Module.finrank_pos
  have hd_le : Module.finrank ℚ ℚ⟮((u : ℝˣ) : ℝ)⟯ ≤ D :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hu_le).toLinearMap)
      (IntermediateField.inclusion hu_le).injective
  exact Set.mem_iUnion₂.mpr ⟨Module.finrank ℚ ℚ⟮((u : ℝˣ) : ℝ)⟯,
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩),
    rfl, hgt1, hnotpp, hpos, hlt⟩

end PaperLib.DiophantineApproximation

namespace PaperLib.Rat

/-- **Rational specialization of the Corvaja–Zannier Theorem**: let `Γ ≤ ℚˣ` be a finitely
generated subgroup, let `δ ∈ ℚˣ`, and let `ε > 0`. Then only finitely many pairs
`(q, u) ∈ ℤ × Γ` satisfy `|δ q u| > 1` and
`0 < ‖δ q u‖_ℤ < H(u)^(-ε) |q|^(-1 - ε)`. -/
theorem finite_corvajaZannier {Γ : Subgroup ℚˣ} (hΓ : Γ.FG) {δ : ℚ} (hδ₀ : δ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    {p : ℤ × Γ |
      1 < |(δ : ℝ) * (p.1 : ℝ) * ((p.2 : ℚˣ) : ℝ)| ∧
      0 < Real.distInt ((δ : ℝ) * (p.1 : ℝ) * ((p.2 : ℚˣ) : ℝ)) ∧
      Real.distInt ((δ : ℝ) * (p.1 : ℝ) * ((p.2 : ℚˣ) : ℝ)) <
        Height.mulHeight₁ ((p.2 : ℚˣ) : ℚ) ^ (-ε) * |(p.1 : ℝ)| ^ (-1 - ε)}.Finite := by
  classical
  let φ : ℚˣ →* ℝˣ := Units.map (_root_.Rat.castHom ℝ).toMonoidHom
  let Γ_ℝ : Subgroup ℝˣ := Γ.map φ
  have hΓ_ℝ : Γ_ℝ.FG := by
    rw [Subgroup.fg_iff]
    obtain ⟨G, hG_clos, hG_fin⟩ := (Subgroup.fg_iff Γ).mp hΓ
    exact ⟨φ '' G, by rw [← MonoidHom.map_closure, hG_clos], hG_fin.image φ⟩
  have halg_ℝ : ∀ u ∈ Γ_ℝ, IsAlgebraic ℚ ((u : ℝˣ) : ℝ) := by
    rintro _ ⟨u, -, rfl⟩
    simpa [φ, eq_ratCast] using isAlgebraic_algebraMap (A := ℝ) (u : ℚ)
  have hfin_ℝ := PaperLib.DiophantineApproximation.finite_corvajaZannier hΓ_ℝ halg_ℝ
    (_root_.Rat.cast_ne_zero.mpr hδ₀) (isAlgebraic_algebraMap δ) hε
  let embed : ℤ × Γ → ℤ × Γ_ℝ := fun p ↦ (p.1, ⟨φ p.2.1, ⟨p.2.1, p.2.2, rfl⟩⟩)
  have hembed_inj : Function.Injective embed := by
    rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ h
    have hq : q₁ = q₂ := congrArg Prod.fst h
    have hu : (u₁ : ℚˣ) = (u₂ : ℚˣ) := by
      have h1 : ((φ u₁.1 : ℝˣ) : ℝ) = ((φ u₂.1 : ℝˣ) : ℝ) :=
        congrArg (fun x : Γ_ℝ ↦ ((x : ℝˣ) : ℝ)) (congrArg Prod.snd h)
      have h2 : (((u₁ : ℚˣ) : ℚ) : ℝ) = (((u₂ : ℚˣ) : ℚ) : ℝ) := by simpa [φ] using h1
      exact Units.ext (_root_.Rat.cast_injective h2)
    exact Prod.ext hq (Subtype.ext hu)
  refine (hfin_ℝ.preimage hembed_inj.injOn).subset ?_
  rintro ⟨q, u⟩ ⟨hgt1, hpos, hlt⟩
  have hcoe_u : (((φ u.1 : ℝˣ) : ℝ)) = ((u : ℚˣ) : ℝ) := by simp [φ]
  have hmul : (δ : ℝ) * (q : ℝ) * (((φ u.1 : ℝˣ) : ℝ)) =
      (δ : ℝ) * (q : ℝ) * ((u : ℚˣ) : ℝ) := by rw [hcoe_u]
  have hnotpp : ¬ IsPseudoPisot ((δ : ℝ) * (q : ℝ) * (((φ u.1 : ℝˣ) : ℝ))) := by
    rw [hmul]
    have hrat_eq : (δ : ℝ) * (q : ℝ) * ((u : ℚˣ) : ℝ) = ((δ * (q : ℚ) * (u : ℚˣ) : ℚ) : ℝ) := by
      push_cast; ring
    rw [hrat_eq] at hpos ⊢
    exact PaperLib.DiophantineApproximation.not_isPseudoPisot_ratCast_of_distInt_pos hpos
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, embed]
  refine ⟨hmul.symm ▸ hgt1, hnotpp, hmul.symm ▸ hpos, ?_⟩
  rw [hmul, hcoe_u, NumberField.absMulHeight₁_ratCast]
  have hbot : ℚ⟮(((u : ℚˣ) : ℚ) : ℝ)⟯ = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨((u : ℚˣ) : ℚ), by simp⟩
  have hfin1 : Module.finrank ℚ ℚ⟮(((u : ℚˣ) : ℚ) : ℝ)⟯ = 1 := by
    rw [hbot, IntermediateField.finrank_bot]
  rw [hfin1, Nat.cast_one]
  exact hlt

/-- **Mahler's Power Theorem (1957), positive-distance form**: for every rational `r > 1`
and `θ ∈ (0, 1)`, only finitely many `n : ℕ` satisfy `0 < Real.distInt (r ^ n) ≤ θ ^ n`. -/
theorem finite_mahler_power_pos {r : ℚ} (hr1 : 1 < r) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    {n : ℕ | 0 < Real.distInt ((r : ℝ) ^ n) ∧ Real.distInt ((r : ℝ) ^ n) ≤ θ ^ n}.Finite := by
  have hr_ne : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hr_real : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hH_gt1 : 1 < Height.mulHeight₁ r := by
    have h1 : |(r : ℝ)| ≤ Height.mulHeight₁ r := by
      rw [_root_.Rat.mulHeight₁_eq_max, _root_.Rat.cast_def, abs_div, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.cast_natCast, Nat.abs_cast]
      have hden_ge : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr r.den_nz
      have hnum_le : (r.num.natAbs : ℝ) ≤ (max r.num.natAbs r.den : ℕ) := by
        exact_mod_cast le_max_left r.num.natAbs r.den
      exact (div_le_self (Nat.cast_nonneg _) hden_ge).trans hnum_le
    exact hr_real.trans_le ((le_abs_self _).trans h1)
  have hH_pos : 0 < Height.mulHeight₁ r := zero_lt_one.trans hH_gt1
  have hlogH : 0 < Real.log (Height.mulHeight₁ r) := Real.log_pos hH_gt1
  have hlogθ : 0 < Real.log θ⁻¹ := Real.log_pos (one_lt_inv₀ hθ0 |>.mpr hθ1)
  let ε : ℝ := Real.log θ⁻¹ / (2 * Real.log (Height.mulHeight₁ r))
  have hε : 0 < ε := by positivity
  let u_r : ℚˣ := Units.mk0 r hr_ne
  let Γ : Subgroup ℚˣ := Subgroup.zpowers u_r
  have hΓ : Γ.FG := (Subgroup.fg_iff Γ).mpr
    ⟨{u_r}, (Subgroup.zpowers_eq_closure u_r).symm, Set.finite_singleton u_r⟩
  have hcz := PaperLib.Rat.finite_corvajaZannier hΓ one_ne_zero hε
  let idx : ℕ → ℤ × Γ := fun n ↦ (1, ⟨u_r ^ n, Subgroup.mem_zpowers_iff.mpr ⟨(n : ℤ), by simp⟩⟩)
  have hidx_inj : Function.Injective idx := by
    intro n₁ n₂ h
    have h1 : (u_r ^ n₁ : ℚˣ) = u_r ^ n₂ := congrArg (fun x : Γ ↦ x.1) (congrArg Prod.snd h)
    have h2 : (r : ℝ) ^ n₁ = (r : ℝ) ^ n₂ := by
      have := congrArg (fun x : ℚˣ ↦ ((x : ℚ) : ℝ)) h1
      simpa [u_r] using this
    exact (pow_right_strictMono₀ hr_real).injective h2
  refine (hcz.preimage hidx_inj.injOn).subset ?_
  rintro n ⟨hpos, hle⟩
  have hn_ne : n ≠ 0 := by
    rintro rfl
    simp at hpos
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn_ne
  have hpow_gt1 : (1 : ℝ) < (r : ℝ) ^ n := one_lt_pow₀ hr_real hn_ne
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, idx, _root_.Rat.cast_one, Int.cast_one, one_mul,
    Units.val_pow_eq_pow_val, _root_.Rat.cast_pow, abs_one, Real.one_rpow, mul_one]
  refine ⟨by simpa [u_r] using hpow_gt1.trans_le (le_abs_self _), by simpa [u_r] using hpos, ?_⟩
  simp only [u_r, Units.val_mk0]
  have hH_pow : Height.mulHeight₁ (r ^ n) ^ (-ε) = θ ^ ((n : ℝ) / 2) := by
    rw [Height.mulHeight₁_pow r n, ← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le,
      Real.rpow_def_of_pos hH_pos, Real.rpow_def_of_pos hθ0]
    congr 1
    have hlog_inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
    dsimp only [ε]
    rw [hlog_inv]
    field_simp [hlogH.ne']
  have hθ_lt : θ ^ n < θ ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_lt_rpow_of_exponent_gt hθ0 hθ1 ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    linarith
  exact hle.trans_lt (hH_pow ▸ hθ_lt)

/-- **Mahler's Power Theorem (1957)**: for every non-integral rational `r > 1` and `θ ∈ (0, 1)`,
only finitely many `n : ℕ` satisfy `Real.distInt (r ^ n) ≤ θ ^ n`. -/
theorem finite_mahler_power {r : ℚ} (hr1 : 1 < r) (hr_notInt : ∀ m : ℤ, r ≠ m)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    {n : ℕ | Real.distInt ((r : ℝ) ^ n) ≤ θ ^ n}.Finite := by
  refine ((finite_mahler_power_pos hr1 hθ0 hθ1).insert 0).subset ?_
  intro n hn
  by_cases hn0 : n = 0
  · exact Or.inl hn0
  right
  refine ⟨?_, hn⟩
  by_contra hnot_pos
  have hzero : Real.distInt ((r : ℝ) ^ n) = 0 :=
    le_antisymm (not_lt.mp hnot_pos) (Real.distInt_nonneg _)
  rw [Real.distInt_def, abs_eq_zero, sub_eq_zero] at hzero
  have hrn_eq : r ^ n = (round ((r : ℝ) ^ n) : ℚ) := by
    apply _root_.Rat.cast_injective (α := ℝ)
    push_cast
    exact hzero
  have hden_ne : r.den ≠ 1 := fun h1 ↦ hr_notInt r.num (_root_.Rat.den_eq_one_iff r |>.mp h1).symm
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hden_ne
  have hnum_pow : (r.num : ℤ) ^ n = round ((r : ℝ) ^ n) * (r.den : ℤ) ^ n := by
    have h1 := congrArg (fun q : ℚ ↦ q * (r.den : ℚ) ^ n) hrn_eq
    have h2 : (r : ℚ) ^ n * (r.den : ℚ) ^ n = (r.num : ℚ) ^ n := by
      rw [← mul_pow, _root_.Rat.mul_den_eq_num]
    rw [h2] at h1
    exact_mod_cast h1
  have hp_dvd_num_pow : p ∣ r.num.natAbs ^ n := by
    have h1 : (p : ℤ) ∣ (r.num : ℤ) ^ n := by
      rcases hp_dvd with ⟨c, hc⟩
      refine ⟨round ((r : ℝ) ^ n) * (c : ℤ) * (r.den : ℤ) ^ (n - 1), ?_⟩
      have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)).symm
      calc (r.num : ℤ) ^ n = round ((r : ℝ) ^ n) * (r.den : ℤ) ^ ((n - 1) + 1) := by
            rw [← hn1, hnum_pow]
        _ = round ((r : ℝ) ^ n) * ((r.den : ℤ) * (r.den : ℤ) ^ (n - 1)) := by rw [pow_succ']
        _ = (p : ℤ) * (round ((r : ℝ) ^ n) * (c : ℤ) * (r.den : ℤ) ^ (n - 1)) := by
            have hden_eq : (r.den : ℤ) = (p : ℤ) * (c : ℤ) := by exact_mod_cast hc
            rw [hden_eq]
            ring
    have h2 := Int.natCast_dvd.mp h1
    simpa [Int.natAbs_pow] using h2
  have hp_dvd_num : p ∣ r.num.natAbs := hp.dvd_of_dvd_pow hp_dvd_num_pow
  exact hp.not_dvd_one (r.reduced ▸ Nat.dvd_gcd hp_dvd_num hp_dvd)

end PaperLib.Rat

namespace PaperLib.DiophantineApproximation

private def pellT : ℕ → ℤ
  | 0 => 2
  | 1 => 6
  | n + 2 => 6 * pellT (n + 1) - pellT n

private def pellU : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | n + 2 => 6 * pellU (n + 1) - pellU n

/-- **Sharpness of the pseudo-Pisot exclusion along `(1 + √2)^(2k)`**: for every `k ≥ 1`,
`u_k = (1 + Real.sqrt 2) ^ (2 * k)` is a degree-`2` Pisot (hence pseudo-Pisot) algebraic unit
satisfying `1 < |u_k|`, `M(u_k) = (1 + Real.sqrt 2) ^ (2 * k)`, `H(u_k) = (1 + Real.sqrt 2) ^ k`,
and `0 < ‖u_k‖_ℤ = (Real.sqrt 2 - 1) ^ (2 * k) = M(u_k)⁻¹ = H(u_k)^(-2) < H(u_k)^(-1)`
`< H(u_k)^(-1/2)`. -/
theorem corvajaZannier_sharpness_one_add_sqrt_two_pow {k : ℕ} (hk : 1 ≤ k) :
    let u : ℝ := (1 + Real.sqrt 2) ^ (2 * k)
    TauCeti.IsPisot u ∧
    IsPseudoPisot u ∧
    1 < |u| ∧
    TauCeti.mahlerMeasure u = (1 + Real.sqrt 2) ^ (2 * k) ∧
    NumberField.absMulHeight₁ u = (1 + Real.sqrt 2) ^ k ∧
    0 < Real.distInt u ∧
    Real.distInt u = (Real.sqrt 2 - 1) ^ (2 * k) ∧
    Real.distInt u = (TauCeti.mahlerMeasure u)⁻¹ ∧
    Real.distInt u = NumberField.absMulHeight₁ u ^ (-2 : ℝ) ∧
    Real.distInt u < NumberField.absMulHeight₁ u ^ (-1 : ℝ) ∧
    Real.distInt u < NumberField.absMulHeight₁ u ^ (-(1 / 2 : ℝ)) := by
  intro u
  have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_gt1 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hsqrt_lt32 : Real.sqrt 2 < 3 / 2 := by
    have : Real.sqrt (9 / 4) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 9 / 4)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let a : ℝ := (1 + Real.sqrt 2) ^ 2
  let b : ℝ := (1 - Real.sqrt 2) ^ 2
  have ha_eq : a = 3 + 2 * Real.sqrt 2 := by dsimp only [a]; linear_combination hsq2
  have hb_eq : b = 3 - 2 * Real.sqrt 2 := by dsimp only [b]; linear_combination hsq2
  have hab_sum : a + b = 6 := by linarith
  have hab_prod : a * b = 1 := by
    calc a * b = (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) := by rw [ha_eq, hb_eq]
      _ = 9 - 4 * Real.sqrt 2 ^ 2 := by ring
      _ = 1 := by linear_combination -4 * hsq2
  have hT_pow : ∀ m : ℕ, a ^ m + b ^ m = (pellT m : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with | ind m ih =>
      match m with
      | 0 => simp [pellT]; norm_num
      | 1 => simp [pellT, hab_sum]
      | m + 2 =>
        have hrec : a ^ (m + 2) + b ^ (m + 2) =
            (a + b) * (a ^ (m + 1) + b ^ (m + 1)) - a * b * (a ^ m + b ^ m) := by ring
        rw [hrec, hab_sum, hab_prod, ih (m + 1) (by omega), ih m (by omega)]
        simp only [pellT, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        ring
  have hU_pow : ∀ m : ℕ, a ^ m - b ^ m = (pellU m : ℝ) * Real.sqrt 2 := by
    intro m
    induction m using Nat.strong_induction_on with | ind m ih =>
      match m with
      | 0 => simp [pellU]
      | 1 => simp only [pellU, pow_one, Int.cast_ofNat]; linarith
      | m + 2 =>
        have hrec : a ^ (m + 2) - b ^ (m + 2) =
            (a + b) * (a ^ (m + 1) - b ^ (m + 1)) - a * b * (a ^ m - b ^ m) := by ring
        rw [hrec, hab_sum, hab_prod, ih (m + 1) (by omega), ih m (by omega)]
        simp only [pellU, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        ring
  have hU_ge : ∀ m : ℕ, 0 ≤ pellU m ∧ pellU m ≤ pellU (m + 1) ∧ 2 * (m : ℤ) ≤ pellU m := by
    intro m
    induction m using Nat.strong_induction_on with | ind m ih =>
      match m with
      | 0 => simp [pellU]
      | 1 => simp [pellU]
      | m + 2 =>
        have h0 := ih m (by omega)
        have h1 := ih (m + 1) (by omega)
        simp only [pellU]; omega
  let u' : ℝ := (Real.sqrt 2 - 1) ^ (2 * k)
  have hu_eq : u = a ^ k := by dsimp only [u, a]; rw [pow_mul]
  have hu'_eq : u' = b ^ k := by dsimp only [u', b]; rw [pow_mul]; congr 1; ring
  have hu_sum : u + u' = (pellT k : ℝ) := by rw [hu_eq, hu'_eq, hT_pow k]
  have hu_prod : u * u' = 1 := by rw [hu_eq, hu'_eq, ← mul_pow, hab_prod, one_pow]
  have hu'_pos : 0 < u' := hu'_eq ▸ pow_pos (sq_pos_of_ne_zero (by linarith)) k
  have hu'_lt_half : u' < 1 / 2 := by
    rw [hu'_eq]
    have hb_lt : b < 1 / 2 := by dsimp only [b]; nlinarith
    have hb_nn : 0 ≤ b := sq_nonneg _
    have hpow_le : b ^ k ≤ b := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      rw [hk1, pow_succ]
      exact mul_le_of_le_one_left hb_nn (pow_le_one₀ hb_nn (by linarith))
    exact hpow_le.trans_lt hb_lt
  have hu_gt1 : 1 < u := hu_eq ▸ one_lt_pow₀ (by linarith) hk_ne
  have hu_not_rat : u ∉ Set.range (algebraMap ℚ ℝ) := by
    rintro ⟨r, hr⟩
    have hr_eq : (r : ℝ) = u := by simpa using hr
    have hsub : u - u' = (pellU k : ℝ) * Real.sqrt 2 := by rw [hu_eq, hu'_eq, hU_pow k]
    have h2u : 2 * u = (pellT k : ℝ) + (pellU k : ℝ) * Real.sqrt 2 := by linarith
    have hUk_ne : (pellU k : ℚ) ≠ 0 := by
      have := (hU_ge k).2.2
      exact Int.cast_ne_zero.mpr (by omega)
    apply irrational_sqrt_two
    refine ⟨(2 * r - (pellT k : ℚ)) / (pellU k : ℚ), ?_⟩
    have hUk_R : (pellU k : ℝ) ≠ 0 := by exact_mod_cast hUk_ne
    push_cast; rw [hr_eq, h2u]; field_simp [hUk_R]; ring
  let P_ℤ : ℤ[X] := X ^ 2 - C (pellT k) * X + 1
  let P_ℚ : ℚ[X] := X ^ 2 - C (pellT k : ℚ) * X + 1
  have hPℤ_monic : P_ℤ.Monic := by dsimp only [P_ℤ]; monicity!
  have hPℚ_monic : P_ℚ.Monic := by dsimp only [P_ℚ]; monicity!
  have hPℚ_deg : P_ℚ.natDegree = 2 := by dsimp only [P_ℚ]; compute_degree!
  have hPℤ_aeval : aeval u P_ℤ = 0 := by
    dsimp only [P_ℤ]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, eq_intCast, map_intCast]
    linear_combination u * hu_sum - hu_prod
  have hu_int : IsIntegral ℤ u := ⟨P_ℤ, hPℤ_monic, hPℤ_aeval⟩
  have hPℚ_aeval : aeval u P_ℚ = 0 := by
    dsimp only [P_ℚ]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, eq_ratCast,
      Rat.cast_intCast]
    linear_combination u * hu_sum - hu_prod
  have hmin_ℚ : minpoly ℚ u = P_ℚ := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hu_int.tower_top) hPℚ_monic
      (minpoly.dvd ℚ u hPℚ_aeval) ?_).symm
    rw [hPℚ_deg]
    exact (minpoly.two_le_natDegree_iff hu_int.tower_top).mpr hu_not_rat
  have hmin_ℤ : minpoly ℤ u = P_ℤ := by
    apply map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hu_int, hmin_ℚ]; simp [P_ℤ, P_ℚ]
  have hfac_ℂ (z : ℂ) : aeval z P_ℚ = (z - (u : ℂ)) * (z - (u' : ℂ)) := by
    dsimp only [P_ℚ]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, eq_ratCast,
      Rat.cast_intCast]
    have hsum_C : ((u : ℂ) + (u' : ℂ)) = (pellT k : ℂ) := by exact_mod_cast hu_sum
    have hprod_C : ((u : ℂ) * (u' : ℂ)) = 1 := by exact_mod_cast hu_prod
    linear_combination z * hsum_C - hprod_C
  have hpisot : TauCeti.IsPisot u := by
    refine TauCeti.isPisot_iff_minpoly_rat.mpr ⟨hu_int, hu_gt1, fun z hz hne ↦ ?_⟩
    rw [hmin_ℚ, mem_aroots] at hz
    have h0 := hfac_ℂ z ▸ hz.2
    rcases mul_eq_zero.mp h0 with hzu | hzu'
    · exact absurd (sub_eq_zero.mp hzu) hne
    · rw [sub_eq_zero.mp hzu', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu'_pos]
      exact hu'_lt_half.trans (by norm_num)
  have hpseudopisot : IsPseudoPisot u := IsPisot.isPseudoPisot hpisot
  have hmahler : TauCeti.mahlerMeasure u = (1 + Real.sqrt 2) ^ (2 * k) := by
    rw [TauCeti.mahlerMeasure_def, TauCeti.primitiveMinpoly_eq_minpoly_int hu_int, hmin_ℤ]
    have hmap : P_ℤ.map (Int.castRingHom ℂ) = (X - C (u : ℂ)) * (X - C (u' : ℂ)) := by
      dsimp only [P_ℤ]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        map_X, Polynomial.map_one, eq_intCast, Polynomial.map_intCast]
      have hsum_C : ((u : ℂ) + (u' : ℂ)) = (pellT k : ℂ) := by exact_mod_cast hu_sum
      have hprod_C : ((u : ℂ) * (u' : ℂ)) = 1 := by exact_mod_cast hu_prod
      calc (X ^ 2 - (pellT k : ℂ[X]) * X + 1 : ℂ[X])
          = X ^ 2 - C (pellT k : ℂ) * X + 1 := by simp
        _ = X ^ 2 - C ((u : ℂ) + (u' : ℂ)) * X + C ((u : ℂ) * (u' : ℂ)) := by
            rw [hsum_C, hprod_C, map_one]
        _ = (X - C (u : ℂ)) * (X - C (u' : ℂ)) := by
            simp only [map_add, map_mul]; ring
    rw [hmap, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
      Polynomial.mahlerMeasure_X_sub_C, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hu_gt1.le),
      Real.norm_of_nonneg hu'_pos.le,
      max_eq_right hu_gt1.le, max_eq_left (hu'_lt_half.le.trans (by norm_num)), mul_one]
  have hH_eq : NumberField.absMulHeight₁ u = (1 + Real.sqrt 2) ^ k := by
    have h1 := TauCeti.mahlerMeasure_eq_absMulHeight₁_pow u
    rw [hmahler, hmin_ℚ, hPℚ_deg] at h1
    have hpow2 : (1 + Real.sqrt 2) ^ (2 * k) = ((1 + Real.sqrt 2) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm]
    rw [hpow2] at h1
    exact (sq_eq_sq₀ (zero_le_one.trans (NumberField.one_le_absMulHeight₁ u))
      (pow_nonneg (by positivity) k)).mp h1.symm
  have hdist_eq : Real.distInt u = (Real.sqrt 2 - 1) ^ (2 * k) := by
    have hdiff_Tk : |u - (pellT k : ℝ)| = u' := by
      have : u - (pellT k : ℝ) = -u' := by linarith
      rw [this, abs_neg, abs_of_pos hu'_pos]
    have hle_u' : Real.distInt u ≤ u' :=
      (Real.distInt_le_abs_sub_int u (pellT k)).trans_eq hdiff_Tk
    have hround_eq : round u = pellT k := by
      have htri : |(round u : ℝ) - (pellT k : ℝ)| ≤ |u - (round u : ℝ)| + |u - (pellT k : ℝ)| := by
        have h := abs_add_le ((round u : ℝ) - u) (u - (pellT k : ℝ))
        rw [sub_add_sub_cancel, abs_sub_comm (round u : ℝ) u] at h
        exact h
      rw [← Real.distInt_def, hdiff_Tk] at htri
      have hlt1 : |((round u - pellT k : ℤ) : ℝ)| < 1 := by push_cast; linarith
      exact sub_eq_zero.mp (by_contra fun hne ↦ by
        have : (1 : ℝ) ≤ |((round u - pellT k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        linarith)
    rw [Real.distInt_def, hround_eq, hdiff_Tk]
  have hdist_inv_M : Real.distInt u = (TauCeti.mahlerMeasure u)⁻¹ := by
    rw [hdist_eq, hmahler, ← inv_pow]
    congr 1
    have hmul1 : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by
      calc (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = Real.sqrt 2 ^ 2 - 1 := by ring
        _ = 1 := by linear_combination hsq2
    exact eq_inv_of_mul_eq_one_right hmul1
  have hH_gt1 : 1 < NumberField.absMulHeight₁ u := hH_eq ▸ one_lt_pow₀ (by linarith) hk_ne
  have hdist_rpow : Real.distInt u = NumberField.absMulHeight₁ u ^ (-2 : ℝ) := by
    rw [hdist_inv_M, hmahler, hH_eq, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  refine ⟨hpisot, hpseudopisot, hu_gt1.trans_le (le_abs_self u), hmahler, hH_eq,
    hdist_eq ▸ hu'_pos, hdist_eq, hdist_inv_M, hdist_rpow, ?_, ?_⟩
  · rw [hdist_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hH_gt1 (by norm_num)
  · rw [hdist_rpow]
    exact (Real.rpow_lt_rpow_of_exponent_lt hH_gt1 (by norm_num : (-2 : ℝ) < -1)).trans
      (Real.rpow_lt_rpow_of_exponent_lt hH_gt1 (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))

end PaperLib.DiophantineApproximation
