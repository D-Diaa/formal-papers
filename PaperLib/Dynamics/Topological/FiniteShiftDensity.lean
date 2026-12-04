module

public import PaperLib.Dynamics.Algebraic.Expansive

import PaperLib.Dynamics.Topological.AbelianPeriodicDensity
import PaperLib.Dynamics.Topological.AbelianExtensionLifting
import PaperLib.Dynamics.Topological.GoursatFleischer
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.IsUniformGroup.Defs

/-!
# Periodic-Point Density for Closed $\mathbb{Z}^d$-Invariant Subgroups of Finite-Alphabet Shifts

This module proves the finite-alphabet core of the Kitchens–Schmidt periodic-point density
theorem (Kitchens–Schmidt 1989, Theorem 7.2 / Proposition 7.3): every closed
$\mathbb{Z}^d$-invariant subgroup $Y \le F^{\mathbb{Z}^d}$ of the full shift over a finite
discrete group $F$ has a dense set of $\mathbb{Z}^d$-periodic points.

## Main declarations

- `PaperLib.Dynamics.Topological.dense_periodicPts_zd_of_subgroup_shiftSpace_finite`:
  every closed $\mathbb{Z}^d$-invariant subgroup $Y \le F^{\mathbb{Z}^d}$ ($F$ finite discrete)
  has dense $\mathbb{Z}^d$-periodic points.

## Proof outline

Building on the minimal normal subgroup decomposition, $\mathbb{Z}^d$-congruence separation, and
Goursat–Fleischer structure lemma in `PaperLib.Dynamics.Topological.GoursatFleischer`, we proceed by
strong induction on $|F|$:

1. **Non-abelian cocycle lifting and density**: on a non-abelian simple direct-power kernel
   $Y_N = Y \cap N^{\mathbb{Z}^d}$, the twisted orbit action on $S$ has orbit-invariant
   stabilizer kernels (since $\mathbb{Z}^d$ is abelian), yielding both coset lifting of periodic
   points from $Y / Y_N$ and density of periodic points in $Y_N$.
2. **Induction on $|F|$**: reduce to $\pi_1(Y) = F$; pick a minimal normal subgroup
   $N \cong S^r$; if $S$ is abelian apply `dense_periodicPts_zd_of_quotient_abelian_expansive`,
   otherwise apply the non-abelian Goursat–Fleischer lift.

## References

- Bruce Kitchens and Klaus Schmidt, *Automorphisms of compact groups*, Ergodic Theory Dynam.
  Systems **9** (1989), 691–735, Theorem 7.2 and Proposition 7.3.
- Klaus Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, Basel, 1995.
-/

public section

open Filter Function Set Topology

namespace PaperLib.Dynamics.Topological

/-! ### Section 4: Non-Abelian Simple Direct-Power Lifting and Density -/

section NonAbelianLift

/-- Unified cocycle-solving and finite-pattern matching lemma for a closed $\mathbb{Z}^d$-invariant
subgroup $H \le ((\mathbb{Z}^d \times \mathrm{Fin}\, r) \to S)$ over a finite non-abelian simple
group $S$ with surjective coordinate projections. -/
private lemma exists_periodic_cocycle_match_nonabelian
    {d r : ℕ} {S : Type*} [Group S] [Finite S] [IsSimpleGroup S] [TopologicalSpace S]
    (hnonab : ¬ ∀ a b : S, a * b = b * a)
    (H : Subgroup ((Multiplicative (Fin d → ℤ) × Fin r) → S))
    (hH_closed : IsClosed (H : Set ((Multiplicative (Fin d → ℤ) × Fin r) → S)))
    (hH_inv : ∀ (g : Multiplicative (Fin d → ℤ)) (h : (Multiplicative (Fin d → ℤ) × Fin r) → S),
      h ∈ H → (fun p ↦ h (g⁻¹ * p.1, p.2)) ∈ H)
    (hH_surj : ∀ (p : Multiplicative (Fin d → ℤ) × Fin r) (s : S), ∃ h ∈ H, h p = s)
    (M : ℕ) (hM_pos : 0 < M)
    (c : powSubgroup d M → H)
    (hc_one : c 1 = 1)
    (hc_mul : ∀ g₁ g₂ : powSubgroup d M,
      (c (g₁ * g₂)).1 = fun p ↦ (c g₁).1 p * (c g₂).1 (g₁.1⁻¹ * p.1, p.2))
    (F : Finset (Multiplicative (Fin d → ℤ) × Fin r))
    (h₀ : H) :
    ∃ (K : ℕ), 0 < K ∧ M ∣ K ∧
      ∃ a : H,
        (∀ g : powSubgroup d M, g.1 ∈ powSubgroup d K →
          ∀ p, (c g).1 p * a.1 (g.1⁻¹ * p.1, p.2) = a.1 p) ∧
        (∀ p ∈ F, a.1 p = h₀.1 p) := by
  classical
  let G := Multiplicative (Fin d → ℤ)
  let I := G × Fin r
  let shiftH : G → H → H := fun g h ↦ ⟨fun p ↦ h.1 (g⁻¹ * p.1, p.2), hH_inv g h.1 h.2⟩
  let st : Setoid I := ⟨coordRel H, coordRel_equivalence H⟩
  let Ω := Quotient st
  obtain ⟨α, hα_apply, hα_mem, hα_out⟩ := goursat_fleischer_closed hnonab H hH_closed hH_surj
  have hrel_shift : ∀ (g : G) (i₁ i₂ : I),
      coordRel H i₁ i₂ → coordRel H (g * i₁.1, i₁.2) (g * i₂.1, i₂.2) := by
    intro g i₁ i₂ hrel
    obtain ⟨γ, hγ⟩ := coordRel_iff.mp hrel
    refine coordRel_iff.mpr ⟨γ, fun h hh ↦ ?_⟩
    have hsh : (fun p : I ↦ h (g * p.1, p.2)) ∈ H := by
      have := hH_inv g⁻¹ h hh; simpa using this
    exact hγ _ hsh
  let gAct : G → Ω → Ω := fun g ↦
    Quotient.lift (fun i : I ↦ Quotient.mk st (g * i.1, i.2))
      (fun i₁ i₂ hrel ↦ Quotient.sound (hrel_shift g i₁ i₂ hrel))
  have hgAct_one : ∀ ω : Ω, gAct 1 ω = ω := fun ω ↦
    Quotient.inductionOn ω fun i ↦ congrArg (Quotient.mk st) (by simp)
  have hgAct_mul : ∀ (g₁ g₂ : G) (ω : Ω), gAct (g₁ * g₂) ω = gAct g₁ (gAct g₂ ω) :=
    fun g₁ g₂ ω ↦ Quotient.inductionOn ω fun i ↦ congrArg (Quotient.mk st) (by simp [mul_assoc])
  let out : Ω → I := Quotient.out
  have hβ_rel : ∀ (g : G) (ω : Ω),
      coordRel H (out (gAct g⁻¹ ω)) (g⁻¹ * (out ω).1, (out ω).2) := by
    intro g ω
    refine Quotient.exact (s := st) ?_
    rw [Quotient.out_eq]
    have h1 : Quotient.mk st (g⁻¹ * (out ω).1, (out ω).2) = gAct g⁻¹ (Quotient.mk st (out ω)) := rfl
    rw [h1, Quotient.out_eq]
  let β : G → Ω → (S ≃* S) := fun g ω ↦ (coordRel_iff.mp (hβ_rel g ω)).choose
  have hβ_apply : ∀ (g : G) (ω : Ω) (h : H),
      (shiftH g h).1 (out ω) = β g ω (h.1 (out (gAct g⁻¹ ω))) := fun g ω h ↦
    (coordRel_iff.mp (hβ_rel g ω)).choose_spec h.1 h.2
  have hβ_one : ∀ (ω : Ω) (s : S), β 1 ω s = s := by
    intro ω s
    obtain ⟨h, hh, hs⟩ := hH_surj (out ω) s
    have h1 := hβ_apply 1 ω ⟨h, hh⟩
    have hsh1 : (shiftH 1 ⟨h, hh⟩).1 (out ω) = h (out ω) := by
      change h (1⁻¹ * (out ω).1, (out ω).2) = h (out ω)
      rw [inv_one, one_mul]
    rw [hsh1, inv_one, hgAct_one] at h1
    dsimp only at h1
    rw [hs] at h1
    exact h1.symm
  have hβ_mul : ∀ (g₁ g₂ : G) (ω : Ω) (s : S),
      β (g₁ * g₂) ω s = β g₁ ω (β g₂ (gAct g₁⁻¹ ω) s) := by
    intro g₁ g₂ ω s
    obtain ⟨h, hh, hs⟩ := hH_surj (out (gAct (g₁ * g₂)⁻¹ ω)) s
    have h1 := hβ_apply (g₁ * g₂) ω ⟨h, hh⟩
    have h2 : (shiftH (g₁ * g₂) ⟨h, hh⟩).1 (out ω) =
        (shiftH g₁ (shiftH g₂ ⟨h, hh⟩)).1 (out ω) := by
      simp [shiftH, mul_inv_rev, mul_assoc]
    rw [h2, hβ_apply g₁ ω (shiftH g₂ ⟨h, hh⟩), hβ_apply g₂ (gAct g₁⁻¹ ω) ⟨h, hh⟩] at h1
    have hact : gAct g₂⁻¹ (gAct g₁⁻¹ ω) = gAct (g₁ * g₂)⁻¹ ω := by
      rw [← hgAct_mul, ← mul_inv_rev]
    dsimp only at h1
    rw [hact, hs] at h1
    exact h1.symm
  let G₀ := powSubgroup d M
  let T : G₀ → Ω → (S ≃ S) := fun g ω ↦
    (β g.1 ω).toEquiv.trans (Equiv.mulLeft ((c g).1 (out ω)))
  have hT_apply : ∀ (g : G₀) (ω : Ω) (s : S), T g ω s = (c g).1 (out ω) * β g.1 ω s :=
    fun _ _ _ ↦ rfl
  have hT_one : ∀ (ω : Ω) (s : S), T 1 ω s = s := by
    intro ω s
    rw [hT_apply, hc_one, hβ_one]
    change 1 * s = s
    exact one_mul s
  have hT_mul : ∀ (g₁ g₂ : G₀) (ω : Ω) (s : S),
      T (g₁ * g₂) ω s = T g₁ ω (T g₂ (gAct g₁.1⁻¹ ω) s) := by
    intro g₁ g₂ ω s
    rw [hT_apply, hT_apply, hT_apply, hc_mul g₁ g₂]
    have hshift : (c g₂).1 (g₁.1⁻¹ * (out ω).1, (out ω).2) =
        β g₁.1 ω ((c g₂).1 (out (gAct g₁.1⁻¹ ω))) := hβ_apply g₁.1 ω (c g₂)
    change (c g₁).1 (out ω) * (c g₂).1 (g₁.1⁻¹ * (out ω).1, (out ω).2) * β (g₁.1 * g₂.1) ω s =
      (c g₁).1 (out ω) * β g₁.1 ω ((c g₂).1 (out (gAct g₁.1⁻¹ ω)) * β g₂.1 (gAct g₁.1⁻¹ ω) s)
    rw [hshift, hβ_mul g₁.1 g₂.1 ω s, map_mul, mul_assoc]
  let stab : Ω → Subgroup G := fun ω ↦
    { carrier := {g : G | gAct g ω = ω}
      one_mem' := hgAct_one ω
      mul_mem' := fun {a b} ha hb ↦ by
        change gAct (a * b) ω = ω
        rw [hgAct_mul, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change gAct a⁻¹ ω = ω
        calc gAct a⁻¹ ω = gAct a⁻¹ (gAct a ω) := by rw [ha]
          _ = gAct (a⁻¹ * a) ω := (hgAct_mul _ _ _).symm
          _ = ω := by rw [inv_mul_cancel, hgAct_one] }
  let stab₀ : Ω → Subgroup G := fun ω ↦ G₀ ⊓ stab ω
  let kerT : Ω → Subgroup G := fun ω ↦
    { carrier := {g : G | ∃ hg : g ∈ G₀, gAct g ω = ω ∧ ∀ s : S, T ⟨g, hg⟩ ω s = s}
      one_mem' := ⟨G₀.one_mem, hgAct_one ω, hT_one ω⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨hg₁, hs₁, hT₁⟩ ⟨hg₂, hs₂, hT₂⟩
        refine ⟨G₀.mul_mem hg₁ hg₂, by rw [hgAct_mul, hs₂, hs₁], fun s ↦ ?_⟩
        have hinv1 : gAct g₁⁻¹ ω = ω := (stab ω).inv_mem hs₁
        change T (⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩) ω s = s
        rw [hT_mul, hinv1, hT₂, hT₁]
      inv_mem' := by
        rintro g ⟨hg, hs, hTg⟩
        have hinv : gAct g⁻¹ ω = ω := (stab ω).inv_mem hs
        refine ⟨G₀.inv_mem hg, hinv, fun s ↦ ?_⟩
        have h1 : T (⟨g, hg⟩ * ⟨g⁻¹, G₀.inv_mem hg⟩) ω s = s := by
          have heq : (⟨g, hg⟩ : G₀) * ⟨g⁻¹, G₀.inv_mem hg⟩ = 1 := Subtype.ext (mul_inv_cancel g)
          rw [heq]; exact hT_one ω s
        rw [hT_mul, hinv, hTg] at h1
        exact h1 }
  have hker_le : ∀ ω : Ω, kerT ω ≤ stab₀ ω := by
    intro ω g hg
    obtain ⟨hg0, hs, _⟩ := hg
    exact ⟨hg0, hs⟩
  have hker_fin : ∀ ω : Ω, Finite (stab₀ ω ⧸ (kerT ω).subgroupOf (stab₀ ω)) := by
    intro ω
    let ψ : stab₀ ω →* Equiv.Perm S :=
      { toFun := fun g ↦ T ⟨g.1, g.2.1⟩ ω
        map_one' := Equiv.ext (hT_one ω)
        map_mul' := fun g₁ g₂ ↦ Equiv.ext fun s ↦ by
          have hinv1 : gAct g₁.1⁻¹ ω = ω := (stab ω).inv_mem g₁.2.2
          change T (⟨g₁.1, g₁.2.1⟩ * ⟨g₂.1, g₂.2.1⟩) ω s =
            T ⟨g₁.1, g₁.2.1⟩ ω (T ⟨g₂.1, g₂.2.1⟩ ω s)
          rw [hT_mul, hinv1] }
    have hker_eq : ψ.ker = (kerT ω).subgroupOf (stab₀ ω) := by
      ext x
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Equiv.ext_iff, Equiv.Perm.one_apply]
      constructor
      · intro h; exact ⟨x.2.1, x.2.2, h⟩
      · intro h; obtain ⟨_, _, hT⟩ := h; exact hT
    rw [← hker_eq]
    exact Finite.of_injective _ (QuotientGroup.kerLift_injective ψ)
  have hstab_orb : ∀ (g : G) (ω : Ω), stab (gAct g ω) = stab ω := by
    intro g ω
    ext h
    change gAct h (gAct g ω) = gAct g ω ↔ gAct h ω = ω
    rw [← hgAct_mul, mul_comm h g, hgAct_mul]
    refine ⟨fun heq ↦ ?_, fun heq ↦ congrArg (gAct g) heq⟩
    have h1 := congrArg (gAct g⁻¹) heq
    simp only [← hgAct_mul, inv_mul_cancel_left, inv_mul_cancel, hgAct_one] at h1
    exact h1
  have hker_orb : ∀ (g : G₀) (ω : Ω), kerT (gAct g.1 ω) = kerT ω := by
    have hsub : ∀ (g : G₀) (ω : Ω), kerT ω ≤ kerT (gAct g.1 ω) := by
      intro g ω h hh
      obtain ⟨hh0, hhs, hhT⟩ := hh
      have hhs' : gAct h (gAct g.1 ω) = gAct g.1 ω := by
        rw [← hgAct_mul, mul_comm h g.1, hgAct_mul, hhs]
      refine ⟨hh0, hhs', fun t ↦ ?_⟩
      obtain ⟨s, rfl⟩ := (T g (gAct g.1 ω)).surjective t
      have hcomm : (⟨h, hh0⟩ : G₀) * g = g * ⟨h, hh0⟩ := Subtype.ext (mul_comm h g.1)
      have ha1 : gAct h⁻¹ (gAct g.1 ω) = gAct g.1 ω := (stab (gAct g.1 ω)).inv_mem hhs'
      have ha2 : gAct g.1⁻¹ (gAct g.1 ω) = ω := by
        rw [← hgAct_mul, inv_mul_cancel, hgAct_one]
      calc T ⟨h, hh0⟩ (gAct g.1 ω) (T g (gAct g.1 ω) s)
          = T ⟨h, hh0⟩ (gAct g.1 ω) (T g (gAct (⟨h, hh0⟩ : G₀).1⁻¹ (gAct g.1 ω)) s) := by
            rw [ha1]
        _ = T (⟨h, hh0⟩ * g) (gAct g.1 ω) s := (hT_mul ⟨h, hh0⟩ g (gAct g.1 ω) s).symm
        _ = T (g * ⟨h, hh0⟩) (gAct g.1 ω) s := by rw [hcomm]
        _ = T g (gAct g.1 ω) (T ⟨h, hh0⟩ (gAct g.1⁻¹ (gAct g.1 ω)) s) :=
            hT_mul g ⟨h, hh0⟩ (gAct g.1 ω) s
        _ = T g (gAct g.1 ω) s := by rw [ha2, hhT]
    intro g ω
    refine le_antisymm ?_ (hsub g ω)
    have h1 := hsub g⁻¹ (gAct g.1 ω)
    have hback : gAct (g⁻¹ : G₀).1 (gAct g.1 ω) = ω := by
      change gAct g.1⁻¹ (gAct g.1 ω) = ω
      rw [← hgAct_mul, inv_mul_cancel, hgAct_one]
    rw [hback] at h1
    exact h1
  let orbRel : Setoid Ω :=
    { r := fun ω₁ ω₂ ↦ ∃ g : G₀, gAct g.1 ω₁ = ω₂
      iseqv :=
        { refl := fun ω ↦ ⟨1, hgAct_one ω⟩
          symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by
            change gAct g.1⁻¹ _ = _
            rw [← hg, ← hgAct_mul, inv_mul_cancel, hgAct_one]⟩
          trans := fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ ↦ ⟨g₂ * g₁, by
            change gAct (g₂.1 * g₁.1) _ = _
            rw [hgAct_mul, h1, h2]⟩ } }
  have horb_fin : Finite (Quotient orbRel) := by
    have _ : G₀.FiniteIndex := finiteIndex_powSubgroup d M hM_pos
    have _ : Finite (G ⧸ G₀) := Subgroup.finite_quotient_of_finiteIndex
    let surjMap : (G ⧸ G₀) × Fin r → Quotient orbRel := fun ⟨q, j⟩ ↦
      Quotient.liftOn' q (fun g ↦ Quotient.mk orbRel (Quotient.mk st (g, j))) (by
        intro g₁ g₂ hrel
        apply Quotient.sound
        change ∃ g : G₀, gAct g.1 (Quotient.mk st (g₁, j)) = Quotient.mk st (g₂, j)
        rw [QuotientGroup.leftRel_apply] at hrel
        refine ⟨⟨g₂ * g₁⁻¹, by
          have : g₁⁻¹ * g₂ ∈ G₀ := hrel
          rwa [mul_comm] at this⟩, ?_⟩
        change Quotient.mk st (g₂ * g₁⁻¹ * g₁, j) = Quotient.mk st (g₂, j)
        simp)
    have hsurj_orb : Function.Surjective surjMap := by
      intro c_orb
      refine Quotient.inductionOn c_orb fun ω ↦ ?_
      refine Quotient.inductionOn ω fun ⟨g, j⟩ ↦ ?_
      exact ⟨(QuotientGroup.mk g, j), rfl⟩
    exact Finite.of_surjective surjMap hsurj_orb
  let _ : Fintype (Quotient orbRel) := Fintype.ofFinite _
  have hK_orb : ∀ o : Quotient orbRel,
      ∃ K : ℕ, 0 < K ∧ powSubgroup d K ⊓ stab₀ (Quotient.out o) ≤ kerT (Quotient.out o) :=
    fun o ↦ exists_powSubgroup_inf_le (kerT (Quotient.out o)) (stab₀ (Quotient.out o))
      (hker_le (Quotient.out o)) (hker_fin (Quotient.out o))
  let K_orb : ℕ := ∏ o : Quotient orbRel, (hK_orb o).choose
  have hK_orb_pos : 0 < K_orb := Finset.prod_pos fun o _ ↦ (hK_orb o).choose_spec.1
  let ΩF : Finset Ω := F.image (Quotient.mk st)
  have hK_pair : ∀ p : ΩF × ΩF,
      ∃ K : ℕ, 0 < K ∧
        (p.1.1 ≠ p.2.1 → ∀ g ∈ powSubgroup d K, gAct g p.1.1 ≠ p.2.1) := by
    intro ⟨⟨ω₁, _⟩, ⟨ω₂, _⟩⟩
    by_cases hne : ω₁ = ω₂
    · exact ⟨1, zero_lt_one, fun h ↦ (h hne).elim⟩
    · by_cases hsame : ∃ g : G, gAct g ω₁ = ω₂
      · obtain ⟨g, hg⟩ := hsame
        have hg_not : g ∉ stab ω₁ := fun h ↦ hne (h.symm.trans hg)
        obtain ⟨K, hK_pos, hK_not⟩ := exists_notMem_powSubgroup_sup (stab ω₁) g hg_not
        refine ⟨K, hK_pos, fun _ h hh hact ↦ hK_not ?_⟩
        change gAct h ω₁ = ω₂ at hact
        rw [Subgroup.mem_sup]
        refine ⟨h, hh, h⁻¹ * g, ?_, by group⟩
        change gAct (h⁻¹ * g) ω₁ = ω₁
        rw [hgAct_mul, hg, ← hact, ← hgAct_mul, inv_mul_cancel, hgAct_one]
      · exact ⟨1, zero_lt_one, fun _ g _ hact ↦ hsame ⟨g, hact⟩⟩
  let K_sep : ℕ := ∏ p : ΩF × ΩF, (hK_pair p).choose
  have hK_sep_pos : 0 < K_sep := Finset.prod_pos fun p _ ↦ (hK_pair p).choose_spec.1
  let K : ℕ := M * K_orb * K_sep
  have hK_pos : 0 < K := Nat.mul_pos (Nat.mul_pos hM_pos hK_orb_pos) hK_sep_pos
  have hK_dvd_M : M ∣ K := ⟨K_orb * K_sep, by dsimp only [K]; ring⟩
  have hpow_le : ∀ {A B : ℕ}, A ∣ B → powSubgroup d B ≤ powSubgroup d A := by
    intro A B hAB g hg
    rw [mem_powSubgroup] at hg ⊢
    intro i
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hAB) (hg i)
  have hHK_le_M : powSubgroup d K ≤ G₀ := hpow_le hK_dvd_M
  have hHK_kill : ∀ (ω : Ω) (g : G₀), g.1 ∈ powSubgroup d K → gAct g.1 ω = ω →
      ∀ s : S, T g ω s = s := by
    intro ω g hgK hfix s
    let o := Quotient.mk orbRel ω
    have hsame : ∃ u : G₀, gAct u.1 (Quotient.out o) = ω :=
      Quotient.exact (Quotient.out_eq o)
    obtain ⟨u, hu⟩ := hsame
    have hK_dvd_o : (hK_orb o).choose ∣ K :=
      dvd_trans (Finset.dvd_prod_of_mem (fun o' ↦ (hK_orb o').choose) (Finset.mem_univ o))
        ⟨M * K_sep, by dsimp only [K]; ring⟩
    have hg_orb : g.1 ∈ powSubgroup d (hK_orb o).choose := hpow_le hK_dvd_o hgK
    have hg_stab : g.1 ∈ stab₀ (Quotient.out o) := by
      refine ⟨g.2, ?_⟩
      have : stab ω = stab (Quotient.out o) := hu ▸ hstab_orb u.1 (Quotient.out o)
      exact this ▸ hfix
    have hg_ker_o : g.1 ∈ kerT (Quotient.out o) :=
      (hK_orb o).choose_spec.2 ⟨hg_orb, hg_stab⟩
    have hg_ker_ω : g.1 ∈ kerT ω := by
      rw [← hu, hker_orb u (Quotient.out o)]
      exact hg_ker_o
    exact hg_ker_ω.2.2 s
  have hHK_sep : ∀ ω₁ ∈ ΩF, ∀ ω₂ ∈ ΩF, ω₁ ≠ ω₂ →
      ∀ g ∈ powSubgroup d K, gAct g ω₁ ≠ ω₂ := by
    intro ω₁ h₁ ω₂ h₂ hne g hgK
    let p : ΩF × ΩF := (⟨ω₁, h₁⟩, ⟨ω₂, h₂⟩)
    have hdvd : (hK_pair p).choose ∣ K :=
      dvd_trans (Finset.dvd_prod_of_mem (fun q ↦ (hK_pair q).choose) (Finset.mem_univ p))
        ⟨M * K_orb, by dsimp only [K]; ring⟩
    exact (hK_pair p).choose_spec.2 hne g (hpow_le hdvd hgK)
  let HK := powSubgroup d K
  let orbHK : Setoid Ω :=
    { r := fun ω₁ ω₂ ↦ ∃ g : HK, gAct g.1 ω₁ = ω₂
      iseqv :=
        { refl := fun ω ↦ ⟨1, hgAct_one ω⟩
          symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by
            change gAct g.1⁻¹ _ = _
            rw [← hg, ← hgAct_mul, inv_mul_cancel, hgAct_one]⟩
          trans := fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ ↦ ⟨g₂ * g₁, by
            change gAct (g₂.1 * g₁.1) _ = _
            rw [hgAct_mul, h1, h2]⟩ } }
  let repHK : Quotient orbHK → Ω := fun o ↦
    if h : ∃ ω : Ω, ω ∈ ΩF ∧ Quotient.mk orbHK ω = o then h.choose else Quotient.out o
  have hrep_mk : ∀ o : Quotient orbHK, Quotient.mk orbHK (repHK o) = o := by
    intro o
    dsimp only [repHK]
    split_ifs with h
    · exact h.choose_spec.2
    · exact Quotient.out_eq o
  have hrep_ΩF : ∀ ω ∈ ΩF, repHK (Quotient.mk orbHK ω) = ω := by
    intro ω hω
    have hex : ∃ ω' : Ω, ω' ∈ ΩF ∧ Quotient.mk orbHK ω' = Quotient.mk orbHK ω := ⟨ω, hω, rfl⟩
    dsimp only [repHK]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    by_contra hne
    obtain ⟨g, hg⟩ := Quotient.exact hex.choose_spec.2
    exact hHK_sep hex.choose hex.choose_spec.1 ω hω hne g.1 g.2 hg
  let initVal : Quotient orbHK → S := fun o ↦
    if repHK o ∈ ΩF then h₀.1 (out (repHK o)) else 1
  have hreach : ∀ ω : Ω, ∃ g : HK, gAct g.1 (repHK (Quotient.mk orbHK ω)) = ω := fun ω ↦
    Quotient.exact (hrep_mk (Quotient.mk orbHK ω))
  let hOf : Ω → G₀ := fun ω ↦ ⟨(hreach ω).choose.1, hHK_le_M (hreach ω).choose.2⟩
  have hhOf_K : ∀ ω : Ω, (hOf ω).1 ∈ HK := fun ω ↦ (hreach ω).choose.2
  have hhOf_act : ∀ ω : Ω, gAct (hOf ω).1 (repHK (Quotient.mk orbHK ω)) = ω := fun ω ↦
    (hreach ω).choose_spec
  let f : Ω → S := fun ω ↦ T (hOf ω) ω (initVal (Quotient.mk orbHK ω))
  let a_fun : I → S := fun p ↦ α p (f (Quotient.mk st p))
  have ha_mem : a_fun ∈ H := hα_mem f
  have ha_out : ∀ ω : Ω, a_fun (out ω) = f ω := by
    intro ω
    dsimp only [a_fun]
    rw [Quotient.out_eq, hα_out]
  refine ⟨K, hK_pos, hK_dvd_M, ⟨a_fun, ha_mem⟩, ?_, ?_⟩
  · intro g hgK p
    have hf_eq : ∀ ω : Ω, T g ω (f (gAct g.1⁻¹ ω)) = f ω := by
      intro ω
      have horb_eq : Quotient.mk orbHK (gAct g.1⁻¹ ω) = Quotient.mk orbHK ω :=
        Quotient.sound ⟨⟨g.1, hgK⟩, by rw [← hgAct_mul, mul_inv_cancel, hgAct_one]⟩
      let o := Quotient.mk orbHK ω
      let h₁ : G₀ := hOf (gAct g.1⁻¹ ω)
      let h₂ : G₀ := hOf ω
      let u : G₀ := h₂⁻¹ * (g * h₁)
      have hu_K : u.1 ∈ HK :=
        HK.mul_mem (HK.inv_mem (hhOf_K ω)) (HK.mul_mem hgK (hhOf_K (gAct g.1⁻¹ ω)))
      have hu_fix : gAct u.1 (repHK o) = repHK o := by
        have h1act : gAct h₁.1 (repHK o) = gAct g.1⁻¹ ω := by
          have h := hhOf_act (gAct g.1⁻¹ ω)
          rw [horb_eq] at h
          exact h
        have h2act : gAct h₂.1 (repHK o) = ω := hhOf_act ω
        calc gAct u.1 (repHK o)
            = gAct h₂.1⁻¹ (gAct g.1 (gAct h₁.1 (repHK o))) := by
              change gAct (h₂.1⁻¹ * (g.1 * h₁.1)) (repHK o) = _
              rw [hgAct_mul, hgAct_mul]
          _ = gAct h₂.1⁻¹ (gAct g.1 (gAct g.1⁻¹ ω)) := by rw [h1act]
          _ = gAct h₂.1⁻¹ ω := by rw [← hgAct_mul g.1 g.1⁻¹, mul_inv_cancel, hgAct_one]
          _ = gAct h₂.1⁻¹ (gAct h₂.1 (repHK o)) := by rw [h2act]
          _ = repHK o := by rw [← hgAct_mul, inv_mul_cancel, hgAct_one]
      have hgh₁ : g * h₁ = h₂ * u := by dsimp only [u]; group
      dsimp only [f]
      rw [horb_eq, ← hT_mul g h₁ ω, hgh₁, hT_mul h₂ u ω]
      have hinv2 : gAct h₂.1⁻¹ ω = repHK o := by
        have h2act : gAct h₂.1 (repHK o) = ω := hhOf_act ω
        rw [← h2act, ← hgAct_mul, inv_mul_cancel, hgAct_one]
      rw [hinv2, hHK_kill (repHK o) u hu_K hu_fix]
    let prod_fun : I → S := fun q ↦ (c g).1 q * a_fun (g.1⁻¹ * q.1, q.2)
    have hprod_mem : prod_fun ∈ H := H.mul_mem (c g).2 (hH_inv g.1 a_fun ha_mem)
    change prod_fun p = a_fun p
    rw [hα_apply p prod_fun hprod_mem, hα_apply p a_fun ha_mem]
    congr 1
    let ω := Quotient.mk st p
    change (c g).1 (out ω) * (shiftH g.1 ⟨a_fun, ha_mem⟩).1 (out ω) = a_fun (out ω)
    rw [hβ_apply g.1 ω ⟨a_fun, ha_mem⟩]
    dsimp only
    rw [ha_out, ha_out]
    exact hf_eq ω
  · intro p hpF
    have hω_mem : Quotient.mk st p ∈ ΩF := Finset.mem_image.mpr ⟨p, hpF, rfl⟩
    let ω := Quotient.mk st p
    have hrep : repHK (Quotient.mk orbHK ω) = ω := hrep_ΩF ω hω_mem
    have hfix : gAct (hOf ω).1 ω = ω := by
      have := hhOf_act ω; rwa [hrep] at this
    have hf_val : f ω = h₀.1 (out ω) := by
      dsimp only [f]
      rw [hHK_kill ω (hOf ω) (hhOf_K ω) hfix]
      dsimp only [initVal]
      rw [hrep, ite_eq_left_iff.mpr (fun h ↦ absurd hω_mem h)]
    dsimp only [a_fun]
    rw [hf_val, ← hα_apply p h₀.1 h₀.2]

end NonAbelianLift

/-! ### Section 5: Induction on Alphabet Size -/

section MainInduction

/-- Auxiliary uniform-action induction on `n ≥ Fintype.card F`. -/
private lemma dense_periodicPts_zd_of_subgroup_shiftSpace_card
    (d : ℕ) : ∀ (n : ℕ) (F : Type*) [Group F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F],
      Fintype.card F ≤ n →
      ∀ (Y : Subgroup (Dynamics.ShiftSpace (Multiplicative (Fin d → ℤ)) F)),
        IsClosed (Y : Set (Dynamics.ShiftSpace (Multiplicative (Fin d → ℤ)) F)) →
        ∀ (hY_inv : ∀ (g : Multiplicative (Fin d → ℤ))
          (y : Dynamics.ShiftSpace (Multiplicative (Fin d → ℤ)) F), y ∈ Y → g • y ∈ Y),
        let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) Y :=
          { smul := fun g y ↦ ⟨g • y.1, hY_inv g y.1 y.2⟩
            one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
            mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1)
            smul_one := fun g ↦ Subtype.ext (smul_one g)
            smul_mul := fun g y₁ y₂ ↦ Subtype.ext (smul_mul' g y₁.1 y₂.1) }
        Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) Y) := by
  classical
  let G := Multiplicative (Fin d → ℤ)
  intro n
  induction n with
  | zero =>
    intro F _ _ _ _ hle
    exact absurd hle (not_le_of_gt Fintype.card_pos)
  | succ n ih =>
    intro F _ _ _ _ hcard Y hY_closed hY_inv
    let _ : MulDistribMulAction G Y :=
      { smul := fun g y ↦ ⟨g • y.1, hY_inv g y.1 y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
        mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1)
        smul_one := fun g ↦ Subtype.ext (smul_one g)
        smul_mul := fun g y₁ y₂ ↦ Subtype.ext (smul_mul' g y₁.1 y₂.1) }
    by_cases hF_triv : Subsingleton F
    · have hY_sub : Subsingleton Y :=
        ⟨fun a b ↦ Subtype.ext (Dynamics.ShiftSpace.ext fun g ↦ Subsingleton.elim (a.1 g) (b.1 g))⟩
      rw [dense_iff_inter_open]
      intro U _ ⟨y, hyU⟩
      refine ⟨y, hyU, ?_⟩
      rw [Dynamics.mem_periodicPts, Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
      exact ⟨⊤, inferInstance, fun g _ ↦ Subsingleton.elim _ _⟩
    · have hF_nontriv : Nontrivial F := not_subsingleton_iff_nontrivial.mp hF_triv
      let eval1 : Dynamics.ShiftSpace G F →* F :=
        { toFun := fun x ↦ x 1
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      let F' : Subgroup F := Y.map eval1
      by_cases hF'_top : F' ≠ ⊤
      · have hF'_lt : Fintype.card F' < Fintype.card F := by
          have hle : Fintype.card F' ≤ Fintype.card F := Fintype.card_subtype_le _
          refine lt_of_le_of_ne hle fun heq ↦ hF'_top ?_
          have := subgroup_eq_of_le_of_card_eq (A := F') (B := ⊤) le_top (by
            rw [Nat.card_eq_fintype_card, Nat.card_congr Subgroup.topEquiv.toEquiv,
              Nat.card_eq_fintype_card, heq])
          exact this
        let incl : Dynamics.ShiftSpace G F' →* Dynamics.ShiftSpace G F :=
          { toFun := fun x ↦ Dynamics.ShiftSpace.ofFun fun g ↦ (x g).1
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        have hincl_cont : Continuous incl :=
          Dynamics.ShiftSpace.continuous_iff.mpr fun g ↦
            continuous_subtype_val.comp (Dynamics.ShiftSpace.continuous_eval g)
        have hincl_inj : Function.Injective incl := fun a b hab ↦
          Dynamics.ShiftSpace.ext fun g ↦ Subtype.ext (congrFun hab g)
        let Y' : Subgroup (Dynamics.ShiftSpace G F') := Y.comap incl
        have hY'_closed : IsClosed (Y' : Set (Dynamics.ShiftSpace G F')) :=
          hY_closed.preimage hincl_cont
        have hY'_inv : ∀ (g : G) (y : Dynamics.ShiftSpace G F'), y ∈ Y' → g • y ∈ Y' :=
          fun g y hy ↦ hY_inv g (incl y) hy
        have hY'_dense := ih F' (by omega) Y' hY'_closed hY'_inv
        have hmemF' : ∀ (y : Y) (g : G), y.1 g ∈ F' := fun y g ↦
          ⟨g⁻¹ • y.1, hY_inv g⁻¹ y.1 y.2, by
            change (g⁻¹ • y.1) 1 = y.1 g
            simp [Dynamics.ShiftSpace.smul_apply]⟩
        let toY' : Y → Y' := fun y ↦ ⟨Dynamics.ShiftSpace.ofFun fun g ↦ ⟨y.1 g, hmemF' y g⟩, y.2⟩
        let fromY' : Y' → Y := fun y' ↦ ⟨incl y'.1, y'.2⟩
        have hfrom_cont : Continuous fromY' :=
          Continuous.subtype_mk (hincl_cont.comp continuous_subtype_val) _
        have hfrom_surj : Function.Surjective fromY' := fun y ↦
          ⟨toY' y, Subtype.ext (Dynamics.ShiftSpace.ext fun _ ↦ rfl)⟩
        let _ : MulDistribMulAction G Y' :=
          { smul := fun g y ↦ ⟨g • y.1, hY'_inv g y.1 y.2⟩
            one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
            mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1)
            smul_one := fun g ↦ Subtype.ext (smul_one g)
            smul_mul := fun g y₁ y₂ ↦ Subtype.ext (smul_mul' g y₁.1 y₂.1) }
        have hfrom_eq : ∀ (g : G) (y' : Y'), fromY' (g • y') = g • fromY' y' := fun _ _ ↦ rfl
        rw [dense_iff_inter_open] at hY'_dense ⊢
        intro U hU ⟨y₀, hy₀⟩
        obtain ⟨y₀', rfl⟩ := hfrom_surj y₀
        obtain ⟨y', hy'U, hy'P⟩ := hY'_dense (fromY' ⁻¹' U) (hU.preimage hfrom_cont) ⟨y₀', hy₀⟩
        refine ⟨fromY' y', hy'U, ?_⟩
        rw [Dynamics.mem_periodicPts, Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at hy'P
        rw [Dynamics.mem_periodicPts, Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
        obtain ⟨H, hH, hfix⟩ := hy'P
        exact ⟨H, hH, fun g hg ↦ by rw [← hfrom_eq, hfix g hg]⟩
      · push Not at hF'_top
        have hY_surj1 : ∀ f : F, ∃ y ∈ Y, y 1 = f := fun f ↦ by
          have hf : f ∈ F' := hF'_top.symm ▸ Subgroup.mem_top f
          exact hf
        obtain ⟨N, hN_norm, hN_ne, hN_min, S, hS_simple, r, hr_pos, ⟨eSN⟩⟩ :=
          exists_minimal_normal_decomp F
        let qF : F →* F ⧸ N := QuotientGroup.mk' N
        have hQN_lt : Fintype.card (F ⧸ N) < Fintype.card F := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          simp only [Nat.card_eq_fintype_card] at hmul
          have hN_gt : 1 < Fintype.card N := by
            have hN_nontriv : Nontrivial N := by
              by_contra h
              rw [not_nontrivial_iff_subsingleton] at h
              apply hN_ne
              ext x
              simp only [Subgroup.mem_bot]
              exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1),
                fun hx ↦ hx ▸ N.one_mem⟩
            exact Fintype.one_lt_card
          have hQ_pos : 0 < Fintype.card (F ⧸ N) := Fintype.card_pos
          have : Fintype.card (F ⧸ N) * 1 < Fintype.card (F ⧸ N) * Fintype.card N :=
            Nat.mul_lt_mul_of_pos_left hN_gt hQ_pos
          rw [mul_one, ← hmul] at this
          exact this
        let shiftQ : Dynamics.ShiftSpace G F →* Dynamics.ShiftSpace G (F ⧸ N) :=
          { toFun := fun x ↦ Dynamics.ShiftSpace.ofFun fun g ↦ qF (x g)
            map_one' := Dynamics.ShiftSpace.ext fun _ ↦ map_one qF
            map_mul' := fun a b ↦ Dynamics.ShiftSpace.ext fun g ↦ map_mul qF (a g) (b g) }
        have hshiftQ_cont : Continuous shiftQ :=
          Dynamics.ShiftSpace.continuous_iff.mpr fun g ↦
            continuous_of_discreteTopology.comp (Dynamics.ShiftSpace.continuous_eval g)
        let _ : DiscreteTopology (F ⧸ N) := Finite.instDiscreteTopology
        let Z : Subgroup (Dynamics.ShiftSpace G (F ⧸ N)) := Y.map shiftQ
        have hZ_closed : IsClosed (Z : Set (Dynamics.ShiftSpace G (F ⧸ N))) :=
          (hY_closed.isCompact.image hshiftQ_cont).isClosed
        have hZ_inv : ∀ (g : G) (z : Dynamics.ShiftSpace G (F ⧸ N)), z ∈ Z → g • z ∈ Z := by
          rintro g _ ⟨y, hy, rfl⟩
          exact ⟨g • y, hY_inv g y hy, rfl⟩
        have hZ_dense := ih (F ⧸ N) (by omega) Z hZ_closed hZ_inv
        let YN : Subgroup Y := (shiftQ.comp Y.subtype).ker
        have hYN_norm : YN.Normal := inferInstance
        have hYN_closed : IsClosed (YN : Set Y) :=
          isClosed_singleton.preimage (hshiftQ_cont.comp continuous_subtype_val)
        have hYN_inv : ∀ (g : G) (y : Y), y ∈ YN → g • y ∈ YN := by
          intro g y hy
          change shiftQ (g • y.1) = 1
          have h1 : shiftQ (g • y.1) = g • shiftQ y.1 := rfl
          rw [h1, show shiftQ y.1 = 1 from hy, smul_one]
        have hYN_mem_N : ∀ (y : YN) (g : G), y.1.1 g ∈ N := fun y g ↦ by
          have h1 : qF (y.1.1 g) = 1 :=
            congrArg (fun x : Dynamics.ShiftSpace G (F ⧸ N) ↦ x g) y.2
          rw [← QuotientGroup.ker_mk' N]
          exact h1
        let _ : MulDistribMulAction G (Y ⧸ YN) :=
          { smul := fun g ↦ QuotientGroup.map YN YN
              { toFun := fun y ↦ g • y, map_one' := smul_one g, map_mul' := smul_mul' g }
              (fun y hy ↦ hYN_inv g y hy)
            one_smul := fun q ↦ QuotientGroup.induction_on q fun y ↦
              congrArg QuotientGroup.mk (one_smul G y)
            mul_smul := fun g₁ g₂ q ↦ QuotientGroup.induction_on q fun y ↦
              congrArg QuotientGroup.mk (mul_smul g₁ g₂ y)
            smul_one := fun g ↦ congrArg QuotientGroup.mk (smul_one g)
            smul_mul := fun g q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun y₁ ↦
              QuotientGroup.induction_on q₂ fun y₂ ↦
                congrArg QuotientGroup.mk (smul_mul' g y₁ y₂) }
        let _ : MulDistribMulAction G Z :=
          { smul := fun g z ↦ ⟨g • z.1, hZ_inv g z.1 z.2⟩
            one_smul := fun z ↦ Subtype.ext (one_smul _ z.1)
            mul_smul := fun g₁ g₂ z ↦ Subtype.ext (mul_smul g₁ g₂ z.1)
            smul_one := fun g ↦ Subtype.ext (smul_one g)
            smul_mul := fun g z₁ z₂ ↦ Subtype.ext (smul_mul' g z₁.1 z₂.1) }
        have hQ_dense : Dense (Dynamics.periodicPts G (Y ⧸ YN)) := by
          let toZ : Y ⧸ YN →* Z :=
            QuotientGroup.lift YN
              { toFun := fun y ↦ ⟨shiftQ y.1, ⟨y.1, y.2, rfl⟩⟩
                map_one' := Subtype.ext (map_one shiftQ)
                map_mul' := fun a b ↦ Subtype.ext (map_mul shiftQ a.1 b.1) }
              (fun y hy ↦ Subtype.ext hy)
          have htoZ_cont : Continuous toZ :=
            continuous_quot_lift _ (Continuous.subtype_mk
              (hshiftQ_cont.comp continuous_subtype_val) _)
          have htoZ_inj : Function.Injective toZ := by
            intro q₁ q₂
            refine QuotientGroup.induction_on q₁ fun y₁ ↦
              QuotientGroup.induction_on q₂ fun y₂ hq ↦ ?_
            rw [QuotientGroup.eq]
            change shiftQ (y₁⁻¹ * y₂).1 = 1
            have hval : shiftQ y₁.1 = shiftQ y₂.1 := congrArg Subtype.val hq
            simp [map_mul, map_inv, hval]
          have htoZ_surj : Function.Surjective toZ := by
            rintro ⟨_, ⟨y, hy, rfl⟩⟩
            exact ⟨QuotientGroup.mk ⟨y, hy⟩, rfl⟩
          have htoZ_eq : ∀ (g : G) (q : Y ⧸ YN), toZ (g • q) = g • toZ q := fun g q ↦
            QuotientGroup.induction_on q fun y ↦ Subtype.ext rfl
          have _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_closed.isCompact
          have _ : CompactSpace (Y ⧸ YN) := Quotient.compactSpace
          let homeo : (Y ⧸ YN) ≃ₜ Z :=
            Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toZ ⟨htoZ_inj, htoZ_surj⟩)
              htoZ_cont
          rw [dense_iff_inter_open] at hZ_dense ⊢
          intro U hU ⟨q₀, hq₀⟩
          obtain ⟨z, hzV, hzP⟩ := hZ_dense (homeo.symm ⁻¹' U)
            (hU.preimage homeo.symm.continuous) ⟨homeo q₀, by simpa using hq₀⟩
          refine ⟨homeo.symm z, hzV, ?_⟩
          rw [Dynamics.mem_periodicPts,
            Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at hzP ⊢
          obtain ⟨H, hH, hfix⟩ := hzP
          refine ⟨H, hH, fun g hg ↦ htoZ_inj ?_⟩
          rw [htoZ_eq]
          have hts : toZ (homeo.symm z) = z := homeo.apply_symm_apply z
          rw [hts, hfix g hg]
        by_cases hS_comm : ∀ a b : S, a * b = b * a
        · have hN_comm : ∀ a b : N, a * b = b * a := fun a b ↦ by
            have := congrArg eSN (show eSN.symm a * eSN.symm b = eSN.symm b * eSN.symm a from
              funext fun i ↦ hS_comm _ _)
            simpa [map_mul] using this
          have hYN_comm : ∀ a b : YN, a * b = b * a := fun a b ↦
            Subtype.ext (Subtype.ext (Dynamics.ShiftSpace.ext fun g ↦
              congrArg Subtype.val (hN_comm ⟨a.1.1 g, hYN_mem_N a g⟩ ⟨b.1.1 g, hYN_mem_N b g⟩)))
          let _ : UniformSpace F := IsTopologicalGroup.rightUniformSpace F
          have _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_closed.isCompact
          have _ : ContinuousConstSMul G Y :=
            ⟨fun g ↦ Continuous.subtype_mk
              ((continuous_const_smul g).comp continuous_subtype_val) _⟩
          have hY_exp : Dynamics.IsUniformlyExpansive G Y :=
            (Dynamics.ShiftSpace.isUniformlyExpansive_of_finite (Γ := G) (S := F)).subtype
              (fun _ _ ↦ rfl)
          let _ : MulDistribMulAction G YN :=
            { smul := fun g y ↦ ⟨g • y.1, hYN_inv g y.1 y.2⟩
              one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
              mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1)
              smul_one := fun g ↦ Subtype.ext (smul_one g)
              smul_mul := fun g y₁ y₂ ↦ Subtype.ext (smul_mul' g y₁.1 y₂.1) }
          have hYN_exp : Dynamics.IsUniformlyExpansive G YN := hY_exp.subtype (fun _ _ ↦ rfl)
          exact dense_periodicPts_zd_of_quotient_abelian_expansive d Y YN hYN_closed hYN_inv
            hYN_comm hYN_exp hQ_dense
        · let N₀ : Subgroup F := (YN.map Y.subtype).map eval1
          have hN₀_le : N₀ ≤ N := by
            rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            exact hYN_mem_N ⟨y, hy⟩ 1
          have hN₀_norm : N₀.Normal := by
            constructor
            rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ f
            obtain ⟨z, hz, hzf⟩ := hY_surj1 f
            have hconj_Y : z * y.1 * z⁻¹ ∈ Y := Y.mul_mem (Y.mul_mem hz y.2) (Y.inv_mem hz)
            have hconj_YN : (⟨z * y.1 * z⁻¹, hconj_Y⟩ : Y) ∈ YN := by
              change shiftQ (z * y.1 * z⁻¹) = 1
              rw [map_mul, map_mul, map_inv, show shiftQ y.1 = 1 from hy, mul_one, mul_inv_cancel]
            exact ⟨z * y.1 * z⁻¹, ⟨⟨z * y.1 * z⁻¹, hconj_Y⟩, hconj_YN, rfl⟩, by
              change (z * y.1 * z⁻¹) 1 = f * y.1 1 * f⁻¹
              simp [hzf]⟩
          rcases hN_min N₀ hN₀_norm hN₀_le with hN₀_bot | hN₀_top
          · have hYN_bot : YN = ⊥ := by
              ext y
              simp only [Subgroup.mem_bot]
              refine ⟨fun hy ↦ Subtype.ext (Dynamics.ShiftSpace.ext fun g ↦ ?_),
                fun hy ↦ hy ▸ YN.one_mem⟩
              have hshift : (g⁻¹ • y) ∈ YN := hYN_inv g⁻¹ y hy
              have hmem : y.1 g ∈ N₀ :=
                ⟨(g⁻¹ • y).1, ⟨g⁻¹ • y, hshift, rfl⟩, by
                  change (g⁻¹ • y.1) 1 = y.1 g
                  simp [Dynamics.ShiftSpace.smul_apply]⟩
              rw [hN₀_bot, Subgroup.mem_bot] at hmem
              exact hmem
            let mkQ : Y →* Y ⧸ YN := QuotientGroup.mk' YN
            have hmk_inj : Function.Injective mkQ := by
              rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hYN_bot]
            have hmk_surj : Function.Surjective mkQ := QuotientGroup.mk'_surjective YN
            have hmk_eq : ∀ (g : G) (y : Y), mkQ (g • y) = g • mkQ y := fun _ _ ↦ rfl
            rw [dense_iff_inter_open] at hQ_dense ⊢
            intro U hU ⟨y₀, hy₀⟩
            have hopen : IsOpen (mkQ '' U) := QuotientGroup.isOpenMap_coe U hU
            obtain ⟨q, ⟨y, hyU, rfl⟩, hqP⟩ :=
              hQ_dense (mkQ '' U) hopen ⟨mkQ y₀, y₀, hy₀, rfl⟩
            refine ⟨y, hyU, ?_⟩
            rw [Dynamics.mem_periodicPts,
              Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at hqP ⊢
            obtain ⟨H, hH, hfix⟩ := hqP
            exact ⟨H, hH, fun g hg ↦ hmk_inj (by rw [hmk_eq, hfix g hg])⟩
          · let _ : TopologicalSpace S := ⊥
            have _ : DiscreteTopology S := ⟨rfl⟩
            let toIS : YN → ((G × Fin r) → S) := fun y p ↦
              eSN.symm ⟨y.1.1 p.1, hYN_mem_N y p.1⟩ p.2
            have htoIS_mul : ∀ a b : YN, toIS (a * b) = toIS a * toIS b := fun a b ↦ by
              funext ⟨g, j⟩
              change eSN.symm ⟨a.1.1 g * b.1.1 g, _⟩ j =
                eSN.symm ⟨a.1.1 g, _⟩ j * eSN.symm ⟨b.1.1 g, _⟩ j
              have h1 : (⟨a.1.1 g * b.1.1 g, hYN_mem_N (a * b) g⟩ : N) =
                  ⟨a.1.1 g, hYN_mem_N a g⟩ * ⟨b.1.1 g, hYN_mem_N b g⟩ := rfl
              rw [h1, map_mul]; rfl
            have htoIS_one : toIS 1 = 1 := by
              funext ⟨g, j⟩
              change eSN.symm 1 j = 1
              rw [map_one]; rfl
            let toISHom : YN →* ((G × Fin r) → S) :=
              { toFun := toIS, map_one' := htoIS_one, map_mul' := htoIS_mul }
            have htoIS_inj : Function.Injective toISHom := by
              intro a b hab
              refine Subtype.ext (Subtype.ext (Dynamics.ShiftSpace.ext fun g ↦ ?_))
              have heqN : (⟨a.1.1 g, hYN_mem_N a g⟩ : N) = ⟨b.1.1 g, hYN_mem_N b g⟩ :=
                eSN.symm.injective (funext fun j ↦ congrFun hab (g, j))
              exact congrArg Subtype.val heqN
            have htoIS_cont : Continuous toISHom :=
              continuous_pi fun ⟨g, j⟩ ↦ by
                have hev : Continuous (fun y : YN ↦ y.1.1 g) :=
                  (Dynamics.ShiftSpace.continuous_eval g).comp
                    (continuous_subtype_val.comp continuous_subtype_val)
                have hfac : (fun y : YN ↦ toISHom y (g, j)) =
                    (fun f : F ↦ if h : f ∈ N then eSN.symm ⟨f, h⟩ j else 1) ∘
                      (fun y : YN ↦ y.1.1 g) := by
                  ext y; simp [toISHom, toIS, hYN_mem_N y g]
                rw [hfac]
                exact continuous_of_discreteTopology.comp hev
            let H : Subgroup ((G × Fin r) → S) := toISHom.range
            have _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_closed.isCompact
            have _ : CompactSpace YN := isCompact_iff_compactSpace.mp hYN_closed.isCompact
            have hH_closed : IsClosed (H : Set ((G × Fin r) → S)) := by
              have h1 : IsClosed (toISHom '' Set.univ) := (isCompact_univ.image htoIS_cont).isClosed
              rwa [Set.image_univ] at h1
            have hH_inv : ∀ (g : G) (h : (G × Fin r) → S),
                h ∈ H → (fun p ↦ h (g⁻¹ * p.1, p.2)) ∈ H := by
              rintro g _ ⟨y, rfl⟩
              refine ⟨⟨g • y.1, hYN_inv g y.1 y.2⟩, ?_⟩
              funext ⟨g', j⟩; rfl
            have hH_surj : ∀ (p : G × Fin r) (s : S), ∃ h ∈ H, h p = s := by
              intro ⟨g, j⟩ s
              let ms : Fin r → S := Pi.mulSingle (M := fun _ : Fin r ↦ S) j s
              have hmem : (eSN ms).1 ∈ N₀ := hN₀_top.symm ▸ (eSN ms).2
              obtain ⟨_, ⟨y, hy, rfl⟩, hy1⟩ := hmem
              let y' : YN := ⟨g • y, hYN_inv g y hy⟩
              refine ⟨toISHom y', ⟨y', rfl⟩, ?_⟩
              change eSN.symm ⟨(g • y.1) g, _⟩ j = s
              have hval : (⟨(g • y.1) g, hYN_mem_N y' g⟩ : N) = eSN ms :=
                Subtype.ext (by
                  change y.1 (g⁻¹ * g) = (eSN ms).1
                  rw [inv_mul_cancel]; exact hy1)
              rw [hval, eSN.symm_apply_apply]
              exact Pi.mulSingle_eq_same (M := fun _ : Fin r ↦ S) j s
            let _ : MulDistribMulAction G YN :=
              { smul := fun g y ↦ ⟨g • y.1, hYN_inv g y.1 y.2⟩
                one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
                mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1)
                smul_one := fun g ↦ Subtype.ext (smul_one g)
                smul_mul := fun g y₁ y₂ ↦ Subtype.ext (smul_mul' g y₁.1 y₂.1) }
            refine dense_periodicPts_of_quotient_and_coset_lift YN (fun _ _ ↦ rfl) hQ_dense ?_ ?_
            · intro y hy_per
              rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at hy_per
              obtain ⟨L, hL, hL_fix⟩ := hy_per
              let M : ℕ := L.index
              have hM_pos : 0 < M := Subgroup.index_pos
              have hpowM : ∀ g : powSubgroup d M, g.1 ∈ L := fun ⟨g, hg⟩ ↦ by
                rw [mem_powSubgroup] at hg
                let x : G := Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd g i / (M : ℤ)
                have hxeq : x ^ M = g := by
                  apply Multiplicative.toAdd.injective
                  ext i
                  rw [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul]
                  exact Int.mul_ediv_cancel' (hg i)
                have hpow1 : (QuotientGroup.mk' L x) ^ M = 1 := by
                  have _ : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
                  let _ : Fintype (G ⧸ L) := Fintype.ofFinite _
                  simp [M, Subgroup.index_eq_card]
                have hmem : x ^ M ∈ L := by
                  rw [← QuotientGroup.ker_mk' L, MonoidHom.mem_ker, map_pow]
                  exact hpow1
                rwa [hxeq] at hmem
              have hc_mem : ∀ g : powSubgroup d M, y⁻¹ * g.1 • y ∈ YN := fun g ↦ by
                have hfix := hL_fix g.1 (hpowM g)
                change QuotientGroup.mk (g.1 • y) = (QuotientGroup.mk y : Y ⧸ YN) at hfix
                exact QuotientGroup.eq.mp hfix.symm
              let c : powSubgroup d M → H := fun g ↦
                ⟨toISHom ⟨y⁻¹ * g.1 • y, hc_mem g⟩, ⟨_, rfl⟩⟩
              have hc_one : c 1 = 1 := Subtype.ext (by
                change toISHom ⟨y⁻¹ * (1 : G) • y, _⟩ = 1
                have : (⟨y⁻¹ * (1 : G) • y, hc_mem 1⟩ : YN) = 1 := Subtype.ext (by simp)
                rw [this, map_one])
              have hc_mul : ∀ g₁ g₂ : powSubgroup d M,
                  (c (g₁ * g₂)).1 = fun p ↦ (c g₁).1 p * (c g₂).1 (g₁.1⁻¹ * p.1, p.2) := by
                intro g₁ g₂
                have hcoc : (⟨y⁻¹ * (g₁.1 * g₂.1) • y, hc_mem (g₁ * g₂)⟩ : YN) =
                    ⟨y⁻¹ * g₁.1 • y, hc_mem g₁⟩ *
                      (g₁.1 • (⟨y⁻¹ * g₂.1 • y, hc_mem g₂⟩ : YN)) := by
                  apply Subtype.ext
                  change y⁻¹ * (g₁.1 * g₂.1) • y = (y⁻¹ * g₁.1 • y) * (g₁.1 • (y⁻¹ * g₂.1 • y))
                  rw [smul_mul', smul_inv', mul_smul]; group
                change toISHom ⟨y⁻¹ * (g₁.1 * g₂.1) • y, hc_mem (g₁ * g₂)⟩ = _
                rw [hcoc, map_mul]
                funext ⟨g, j⟩; rfl
              obtain ⟨K, hK_pos, hM_dvd_K, ⟨aH, haH_mem⟩, ha_coc, _⟩ :=
                exists_periodic_cocycle_match_nonabelian hS_comm H hH_closed hH_inv hH_surj
                  M hM_pos c hc_one hc_mul ∅ 1
              obtain ⟨a, ha_eq⟩ := haH_mem
              refine ⟨a, ?_⟩
              rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
              have hK_fin : (powSubgroup d K).FiniteIndex := finiteIndex_powSubgroup d K hK_pos
              refine ⟨powSubgroup d K, hK_fin, fun g hgK ↦ ?_⟩
              have hgM : g ∈ powSubgroup d M := by
                rw [mem_powSubgroup] at hgK ⊢
                intro i
                exact dvd_trans (Int.natCast_dvd_natCast.mpr hM_dvd_K) (hgK i)
              have heq_IS : toISHom (⟨y⁻¹ * g • y, hc_mem ⟨g, hgM⟩⟩ * (g • a)) = toISHom a := by
                rw [map_mul]
                funext ⟨g', j⟩
                have h1 := ha_coc ⟨g, hgM⟩ hgK (g', j)
                have hsh : toISHom (g • a) (g', j) = aH (g⁻¹ * g', j) := by rw [← ha_eq]; rfl
                change toISHom ⟨y⁻¹ * g • y, hc_mem ⟨g, hgM⟩⟩ (g', j) *
                  toISHom (g • a) (g', j) = toISHom a (g', j)
                rw [hsh, ha_eq]
                exact h1
              have heq_YN : (⟨y⁻¹ * g • y, hc_mem ⟨g, hgM⟩⟩ : YN) * (g • a) = a :=
                htoIS_inj heq_IS
              have hval := congrArg Subtype.val heq_YN
              change (y⁻¹ * g • y) * (g • a.1) = a.1 at hval
              have hmul := congrArg (y * ·) hval
              simpa [smul_mul', mul_assoc] using hmul
            · rw [dense_iff_inter_open]
              intro U hU ⟨y₀, hy₀⟩
              obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU
              obtain ⟨W, hW_open, hWV⟩ := isOpen_induced_iff.mp hV_open
              have hy₀V : y₀.1 ∈ V := by rwa [← hVU] at hy₀
              have hy₀W : y₀.1.1 ∈ W := by rwa [← hWV] at hy₀V
              let eShift : Dynamics.ShiftSpace G F ≃ₜ (G → F) :=
                { toFun := Dynamics.ShiftSpace.toFun
                  invFun := Dynamics.ShiftSpace.ofFun
                  left_inv := Dynamics.ShiftSpace.ofFun_toFun
                  right_inv := Dynamics.ShiftSpace.toFun_ofFun
                  continuous_toFun := continuous_pi fun g ↦ Dynamics.ShiftSpace.continuous_eval g
                  continuous_invFun := Dynamics.ShiftSpace.continuous_iff.mpr fun g ↦
                    continuous_apply g }
              have hW_nhds : eShift.symm ⁻¹' W ∈ 𝓝 (eShift y₀.1.1) :=
                (hW_open.preimage eShift.symm.continuous).mem_nhds
                  (by simpa [Set.mem_preimage] using hy₀W)
              rw [nhds_pi, Filter.mem_pi] at hW_nhds
              obtain ⟨S_fin, hS_fin, t, ht, hSt⟩ := hW_nhds
              let F_set : Finset (G × Fin r) := hS_fin.toFinset ×ˢ Finset.univ
              let c1 : powSubgroup d 1 → H := fun _ ↦ 1
              obtain ⟨K, hK_pos, _, ⟨aH, haH_mem⟩, ha_fix, ha_match⟩ :=
                exists_periodic_cocycle_match_nonabelian hS_comm H hH_closed hH_inv hH_surj
                  1 zero_lt_one c1 rfl (fun _ _ ↦ by funext _; simp [c1]) F_set
                  ⟨toISHom y₀, ⟨y₀, rfl⟩⟩
              obtain ⟨a, ha_eq⟩ := haH_mem
              refine ⟨a, ?_, ?_⟩
              · rw [← hVU, Set.mem_preimage, ← hWV, Set.mem_preimage]
                have ha_mem_pre : eShift a.1.1 ∈ eShift.symm ⁻¹' W := by
                  refine hSt fun g hgS ↦ ?_
                  have ha_g : a.1.1 g = y₀.1.1 g := by
                    have hN_eq : (⟨a.1.1 g, hYN_mem_N a g⟩ : N) =
                        ⟨y₀.1.1 g, hYN_mem_N y₀ g⟩ := by
                      apply eSN.symm.injective
                      funext j
                      have hp : (g, j) ∈ F_set :=
                        Finset.mem_product.mpr ⟨hS_fin.mem_toFinset.mpr hgS, Finset.mem_univ j⟩
                      have hm := ha_match (g, j) hp
                      change aH (g, j) = toISHom y₀ (g, j) at hm
                      rw [← ha_eq] at hm
                      exact hm
                    exact congrArg Subtype.val hN_eq
                  change a.1.1 g ∈ t g
                  rw [ha_g]
                  exact mem_of_mem_nhds (ht g)
                simpa [Set.mem_preimage] using ha_mem_pre
              · rw [Dynamics.mem_periodicPts,
                  Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
                have hK_fin : (powSubgroup d K).FiniteIndex := finiteIndex_powSubgroup d K hK_pos
                refine ⟨powSubgroup d K, hK_fin, fun g hgK ↦ ?_⟩
                apply htoIS_inj
                funext ⟨g', j⟩
                have hg1 : g ∈ powSubgroup d 1 := by
                  rw [mem_powSubgroup]; intro i; simp
                have hf := ha_fix ⟨g, hg1⟩ hgK (g', j)
                have hsh : toISHom (g • a) (g', j) = aH (g⁻¹ * g', j) := by rw [← ha_eq]; rfl
                rw [hsh, ha_eq]
                simpa [c1] using hf

/-- **Finite-alphabet Kitchens–Schmidt theorem** (Kitchens–Schmidt 1989, Theorem 7.2 /
Proposition 7.3): every closed $\mathbb{Z}^d$-invariant subgroup $Y \le F^{\mathbb{Z}^d}$ of the
full shift over a finite discrete group $F$ has a dense set of $\mathbb{Z}^d$-periodic points. -/
theorem dense_periodicPts_zd_of_subgroup_shiftSpace_finite
    (d : ℕ) (F : Type*) [Group F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (Y : Subgroup (Dynamics.ShiftSpace (Multiplicative (Fin d → ℤ)) F))
    (hY_closed : IsClosed (Y : Set (Dynamics.ShiftSpace (Multiplicative (Fin d → ℤ)) F)))
    (hY_inv : ∀ (g : Multiplicative (Fin d → ℤ))
      (y : Dynamics.ShiftSpace (Multiplicative (Fin d → ℤ)) F), y ∈ Y → g • y ∈ Y) :
    let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) Y :=
      { smul := fun g y ↦ ⟨g • y.1, hY_inv g y.1 y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
        mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1)
        smul_one := fun g ↦ Subtype.ext (smul_one g)
        smul_mul := fun g y₁ y₂ ↦ Subtype.ext (smul_mul' g y₁.1 y₂.1) }
    Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) Y) := by
  let _ : Fintype F := Fintype.ofFinite F
  exact dense_periodicPts_zd_of_subgroup_shiftSpace_card d (Fintype.card F) F le_rfl Y
    hY_closed hY_inv

end MainInduction

end PaperLib.Dynamics.Topological
