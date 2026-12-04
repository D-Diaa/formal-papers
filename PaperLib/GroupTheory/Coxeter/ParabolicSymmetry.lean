module

public import PaperLib.GroupTheory.Coxeter.ParabolicChambers

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Parabolic Fixed-Chamber Symmetry and Minimal Coset Representatives

Building on `PaperLib.GroupTheory.Coxeter.ParabolicChambers`, this module establishes:
1. The coset bijection identity summing `τ(R, u * a)` over `a ∈ Q ⊓ R`.
2. Möbius inversion over the finite poset of parabolic subgroups and strong induction to prove
   the parabolic fixed-chamber symmetry theorem `f(P, Q) = f(Q, P)`.
3. The evaluation of `τ(u W_J u⁻¹, q)` in terms of minimal coset representatives
   `cs.IsMinimalCosetRep J`.

## Main declarations

* `PaperLib.Coxeter.parabolicFixedSum_symm`: `f(P, Q) = f(Q, P)` for all parabolic subgroups
  `P, Q ≤ W` of a finite Coxeter system `(W, B)`.
* `PaperLib.Coxeter.parabolicFixedCount_conj_parabolic`:
  `τ(u W_J u⁻¹, q) = |{a ∈ W_J | cs.IsMinimalCosetRep J ((u * a)⁻¹ * q⁻¹ * (u * a))}|`.

* D. Blessenohl, C. Hohlweg, M. Schocker (2005), *A symmetry of the descent algebra of a finite
  Coxeter group*, Adv. Math. 193(2), 416--437, Main Theorem and Section 3.
*
  (`\label{sec:coxeter-parabolic-symmetry}`):
  * `\label{thm:coxeter-parabolic-fixed-sum-symm}`: `PaperLib.Coxeter.parabolicFixedSum_symm`.
  * `\label{thm:coxeter-parabolic-fixed-count-conj}`:
    `PaperLib.Coxeter.parabolicFixedCount_conj_parabolic`.
-/

public section

namespace PaperLib.Coxeter

section ParabolicSymmetry

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def cosetCentralizerTerm (Q₀ : Subgroup W) (u r : W) : ℕ := by
  classical
  exact if parabolicCore Q₀ r ⊓ parabolicClosure cs {r} = ⊥ then
    Nat.card {a : Q₀ // (u * a.1) * r = r * (u * a.1)}
  else 0

/-- **Coset Bijection Identity**: for parabolic subgroups `R, Q` and `u ∈ Q ∩ N_W(R)`
(with `Q₀ := Q ⊓ R`), summing `τ(R, u * a)` over `a ∈ Q₀` equals summing `|C_{u Q₀}(r)|`
over all `r ∈ R` with `H(Q₀, r) ⊓ P(r) = ⊥`. -/
private lemma sum_coset_parabolicFixedCount [Finite W] {R Q : Subgroup W}
    [Fintype (Q ⊓ R : Subgroup W)] [Fintype R]
    (hR : IsParabolic cs R) (hQ : IsParabolic cs Q) {u : W}
    (huQ : u ∈ Q) (huN : u ∈ Subgroup.normalizer (R : Set W)) :
    ∑ a : (Q ⊓ R : Subgroup W), parabolicFixedCount cs R (u * a.1) =
      ∑ r : R, cosetCentralizerTerm cs (Q ⊓ R) u r.1 := by
  classical
  have hChFin : (parabolicChambers cs R).Finite := parabolicChambers_finite cs R
  let _ : Fintype (parabolicChambers cs R) := hChFin.fintype
  obtain ⟨φ, rfl⟩ := (isParabolic_iff_exists_dualStabilizer cs).mp hQ
  let Q₀ : Subgroup W := cs.dualStabilizer φ ⊓ R
  have hua_norm : ∀ a : Q₀, u * a.1 ∈ Subgroup.normalizer (R : Set W) := fun a ↦
    mul_mem huN (Subgroup.le_normalizer a.2.2)
  have hua_fix : ∀ a : Q₀, cs.dualRepresentation (u * a.1) φ = φ := fun a ↦
    cs.mem_dualStabilizer_iff.mp (mul_mem huQ a.2.1)
  have hlhs : ∑ a : Q₀, parabolicFixedCount cs R (u * a.1) =
      Nat.card {p : parabolicChambers cs R × Q₀ //
        actSignPattern cs (u * p.2.1) p.1.1 = p.1.1} := by
    let _ := Fintype.ofFinite
      {p : parabolicChambers cs R × Q₀ // actSignPattern cs (u * p.2.1) p.1.1 = p.1.1}
    have hsum : ∀ a : Q₀, parabolicFixedCount cs R (u * a.1) =
        Nat.card {C : parabolicChambers cs R // actSignPattern cs (u * a.1) C.1 = C.1} :=
      fun a ↦ (card_fixedChambers_eq_parabolicFixedCount cs hR (hua_norm a)).symm
    simp_rw [hsum, Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨a, ⟨C, hC⟩⟩ ↦ ⟨(C, a), hC⟩
        invFun := fun ⟨(C, a), hC⟩ ↦ ⟨a, ⟨C, hC⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨(_, _), _⟩ ↦ rfl }
  let X := {p : parabolicChambers cs R × R //
    chamberProj cs R φ (actSignPattern cs p.2.1 p.1.1) = p.1.1}
  let toCh : X → parabolicChambers cs R := fun p ↦
    ⟨actSignPattern cs p.1.2.1 p.1.1.1,
      actSignPattern_mem_parabolicChambers cs (Subgroup.le_normalizer p.1.2.2) p.1.1.2⟩
  let ofCh : parabolicChambers cs R → X := fun C' ↦
    let C := chamberProj cs R φ C'.1
    have hC : C ∈ parabolicChambers cs R := chamberProj_mem_parabolicChambers cs R φ C'.2
    let r := Classical.choose (parabolicChambers_simply_transitive cs hR hC C'.2)
    have hr : actSignPattern cs r.1 C = C'.1 :=
      (Classical.choose_spec (parabolicChambers_simply_transitive cs hR hC C'.2)).1
    ⟨(⟨C, hC⟩, r), by rw [hr]⟩
  have hΨ_bij : Function.Bijective toCh := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ofCh, fun p ↦ ?_, fun C' ↦ ?_⟩
    · refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change chamberProj cs R φ (actSignPattern cs p.1.2.1 p.1.1.1) = p.1.1.1
        exact p.2
      · have hC : chamberProj cs R φ (actSignPattern cs p.1.2.1 p.1.1.1) ∈
            parabolicChambers cs R := p.2.symm ▸ p.1.1.2
        have hspec := Classical.choose_spec
          (parabolicChambers_simply_transitive cs hR hC (toCh p).2)
        have hp_act : actSignPattern cs p.1.2.1
            (chamberProj cs R φ (actSignPattern cs p.1.2.1 p.1.1.1)) = (toCh p).1 := by
          rw [p.2]
        exact (hspec.2 p.1.2 hp_act).symm
    · refine Subtype.ext ?_
      exact (Classical.choose_spec
        (parabolicChambers_simply_transitive cs hR
          (chamberProj_mem_parabolicChambers cs R φ C'.2) C'.2)).1
  let Ψ : X ≃ parabolicChambers cs R := Equiv.ofBijective toCh hΨ_bij
  have hΨ_fix : ∀ (p : X) (a : Q₀),
      actSignPattern cs (u * a.1) (Ψ p).1 = (Ψ p).1 ↔
        actSignPattern cs (u * a.1) p.1.1.1 = p.1.1.1 ∧
          (u * a.1) * p.1.2.1 = p.1.2.1 * (u * a.1) := by
    intro p a
    let q := u * a.1
    have hqN : q ∈ Subgroup.normalizer (R : Set W) := hua_norm a
    have hqφ : cs.dualRepresentation q φ = φ := hua_fix a
    constructor
    · intro hfix
      have hfix' : actSignPattern cs q (actSignPattern cs p.1.2.1 p.1.1.1) =
          actSignPattern cs p.1.2.1 p.1.1.1 := hfix
      have hCfix : actSignPattern cs q p.1.1.1 = p.1.1.1 := by
        calc actSignPattern cs q p.1.1.1
            = actSignPattern cs q (chamberProj cs R φ (actSignPattern cs p.1.2.1 p.1.1.1)) := by
                rw [p.2]
          _ = chamberProj cs R (cs.dualRepresentation q φ)
                (actSignPattern cs q (actSignPattern cs p.1.2.1 p.1.1.1)) :=
                (chamberProj_normalizer_equiv cs hqN φ _).symm
          _ = chamberProj cs R φ (actSignPattern cs p.1.2.1 p.1.1.1) := by
                rw [hqφ, hfix']
          _ = p.1.1.1 := p.2
      have hqr_mem : q * p.1.2.1 * q⁻¹ ∈ R :=
        (Subgroup.mem_normalizer_iff.mp hqN p.1.2.1).mp p.1.2.2
      have hqr_act : actSignPattern cs (q * p.1.2.1 * q⁻¹) p.1.1.1 = (Ψ p).1 := by
        calc actSignPattern cs (q * p.1.2.1 * q⁻¹) p.1.1.1
            = actSignPattern cs q
                (actSignPattern cs p.1.2.1 (actSignPattern cs q⁻¹ p.1.1.1)) := by
                rw [actSignPattern_mul, actSignPattern_mul]
          _ = actSignPattern cs q (actSignPattern cs p.1.2.1 p.1.1.1) := by
                have hinv : actSignPattern cs q⁻¹ p.1.1.1 = p.1.1.1 := by
                  calc actSignPattern cs q⁻¹ p.1.1.1
                      = actSignPattern cs q⁻¹ (actSignPattern cs q p.1.1.1) := by rw [hCfix]
                    _ = p.1.1.1 := by
                          rw [← actSignPattern_mul, inv_mul_cancel, actSignPattern_one]
                rw [hinv]
          _ = (Ψ p).1 := hfix
      obtain ⟨_, _, huniq⟩ := parabolicChambers_simply_transitive cs hR p.1.1.2 (Ψ p).2
      have heq : q * p.1.2.1 * q⁻¹ = p.1.2.1 := congrArg Subtype.val
        ((huniq ⟨q * p.1.2.1 * q⁻¹, hqr_mem⟩ hqr_act).trans (huniq p.1.2 rfl).symm)
      refine ⟨hCfix, ?_⟩
      calc q * p.1.2.1 = (q * p.1.2.1 * q⁻¹) * q := by group
        _ = p.1.2.1 * q := by rw [heq]
    · rintro ⟨hCfix, hcomm⟩
      calc actSignPattern cs q (actSignPattern cs p.1.2.1 p.1.1.1)
          = actSignPattern cs (q * p.1.2.1) p.1.1.1 := (actSignPattern_mul cs _ _ _).symm
        _ = actSignPattern cs (p.1.2.1 * q) p.1.1.1 := by rw [hcomm]
        _ = actSignPattern cs p.1.2.1 (actSignPattern cs q p.1.1.1) := actSignPattern_mul cs _ _ _
        _ = actSignPattern cs p.1.2.1 p.1.1.1 := by rw [hCfix]
  let _ : Fintype X := Fintype.ofEquiv _ Ψ.symm
  have hmid : Nat.card {p : parabolicChambers cs R × Q₀ //
      actSignPattern cs (u * p.2.1) p.1.1 = p.1.1} =
      ∑ r : R, Nat.card {p : fixedProjChambers cs R φ r.1 ×
        {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} //
          actSignPattern cs (u * p.2.1.1) p.1.1 = p.1.1} := by
    let _ := Fintype.ofFinite
      {p : parabolicChambers cs R × Q₀ // actSignPattern cs (u * p.2.1) p.1.1 = p.1.1}
    have hfin_r : ∀ r : R, Finite {p : fixedProjChambers cs R φ r.1 ×
        {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} //
          actSignPattern cs (u * p.2.1.1) p.1.1 = p.1.1} := by
      intro r
      have hSfin : (fixedProjChambers cs R φ r.1).Finite :=
        hChFin.subset fun _ h ↦ ((mem_fixedProjChambers_iff cs).mp h).1
      let _ : Finite (fixedProjChambers cs R φ r.1) := hSfin.to_subtype
      infer_instance
    let _ : ∀ r : R, Fintype {p : fixedProjChambers cs R φ r.1 ×
        {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} //
          actSignPattern cs (u * p.2.1.1) p.1.1 = p.1.1} := fun r ↦
      @Fintype.ofFinite _ (hfin_r r)
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨(C', a), hfix⟩ ↦
          let x := Ψ.symm C'
          have hfx := (hΨ_fix x a).mp (by rw [Ψ.apply_symm_apply]; exact hfix)
          ⟨x.1.2,
            ⟨(⟨x.1.1.1, (mem_fixedProjChambers_iff cs).mpr ⟨x.1.1.2, x.2⟩⟩,
              ⟨a, hfx.2⟩), hfx.1⟩⟩
        invFun := fun ⟨r, ⟨(⟨C, hC⟩, ⟨a, hcomm⟩), hCfix⟩⟩ ↦
          let hC' := (mem_fixedProjChambers_iff cs).mp hC
          let x : X := ⟨(⟨C, hC'.1⟩, r), hC'.2⟩
          ⟨(Ψ x, a), (hΨ_fix x a).mpr ⟨hCfix, hcomm⟩⟩
        left_inv := fun ⟨(C', a), _⟩ ↦ by
          refine Subtype.ext (Prod.ext ?_ rfl)
          exact Ψ.apply_symm_apply C'
        right_inv := fun ⟨r, ⟨(⟨C, hC⟩, ⟨a, hcomm⟩), hCfix⟩⟩ ↦ by
          let hC' := (mem_fixedProjChambers_iff cs).mp hC
          let x : X := ⟨(⟨C, hC'.1⟩, r), hC'.2⟩
          have hsym : Ψ.symm (Ψ x) = x := Ψ.symm_apply_apply x
          have hgen : ∀ (y : X) (hy : y = x)
              (hfx : actSignPattern cs (u * a.1) y.1.1.1 = y.1.1.1 ∧
                (u * a.1) * y.1.2.1 = y.1.2.1 * (u * a.1)),
              (⟨y.1.2, ⟨(⟨y.1.1.1, (mem_fixedProjChambers_iff cs).mpr ⟨y.1.1.2, y.2⟩⟩,
                ⟨a, hfx.2⟩), hfx.1⟩⟩ :
                Σ r' : R, {p : fixedProjChambers cs R φ r'.1 ×
                  {a : Q₀ // (u * a.1) * r'.1 = r'.1 * (u * a.1)} //
                  actSignPattern cs (u * p.2.1.1) p.1.1 = p.1.1}) =
                ⟨r, ⟨(⟨C, hC⟩, ⟨a, hcomm⟩), hCfix⟩⟩ := by
            rintro y rfl _
            rfl
          exact hgen (Ψ.symm (Ψ x)) hsym
            ((hΨ_fix (Ψ.symm (Ψ x)) a).mp
              (by rw [Ψ.apply_symm_apply]; exact (hΨ_fix x a).mpr ⟨hCfix, hcomm⟩)) }
  change ∑ a : Q₀, parabolicFixedCount cs R (u * a.1) =
    ∑ r : R, cosetCentralizerTerm cs Q₀ u r.1
  rw [hlhs, hmid]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrN : r.1 ∈ Subgroup.normalizer (R : Set W) := Subgroup.le_normalizer r.2
  obtain ⟨hempty, hnonempty⟩ := fixedProjChambers_structure cs hR φ hrN
  dsimp only [cosetCentralizerTerm]
  split_ifs with hbot
  · by_cases hca : Nonempty {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)}
    · obtain ⟨a₁⟩ := hca
      obtain ⟨_, hst⟩ := hnonempty hbot
      have huQ₀ : u ∈ Subgroup.normalizer (Q₀ : Set W) := by
        rw [Subgroup.mem_normalizer_iff]
        intro x
        constructor
        · rintro ⟨hxQ, hxR⟩
          have huQ' : u ∈ cs.dualStabilizer φ := huQ
          have huQinv : u⁻¹ ∈ cs.dualStabilizer φ := (cs.dualStabilizer φ).inv_mem huQ'
          exact ⟨(cs.dualStabilizer φ).mul_mem ((cs.dualStabilizer φ).mul_mem huQ' hxQ) huQinv,
            (Subgroup.mem_normalizer_iff.mp huN x).mp hxR⟩
        · intro hx
          have h1 : u * x * u⁻¹ ∈ cs.dualStabilizer φ := hx.1
          have h2 := (Subgroup.mem_normalizer_iff.mp huN x).mpr hx.2
          have hxQ : x ∈ cs.dualStabilizer φ := by
            have : x = u⁻¹ * (u * x * u⁻¹) * u := by group
            have huQ' : u ∈ cs.dualStabilizer φ := huQ
            have huQinv : u⁻¹ ∈ cs.dualStabilizer φ := (cs.dualStabilizer φ).inv_mem huQ'
            exact this ▸
              (cs.dualStabilizer φ).mul_mem ((cs.dualStabilizer φ).mul_mem huQinv h1) huQ'
          exact ⟨hxQ, h2⟩
      have hfst_bij : Function.Bijective (fun p :
          {p : fixedProjChambers cs R φ r.1 ×
            {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} //
              actSignPattern cs (u * p.2.1.1) p.1.1 = p.1.1} ↦ p.1.1) := by
        refine ⟨fun p₁ p₂ heq ↦ ?_, fun C ↦ ?_⟩
        · refine Subtype.ext (Prod.ext heq ?_)
          have hCeq : p₁.1.1.1 = p₂.1.1.1 := congrArg Subtype.val heq
          let g := (u * p₁.1.2.1.1) * (u * p₂.1.2.1.1)⁻¹
          have hgQ₀ : g ∈ Q₀ := by
            have hg_eq : g = u * (p₁.1.2.1.1 * p₂.1.2.1.1⁻¹) * u⁻¹ := by dsimp [g]; group
            rw [hg_eq]
            exact (Subgroup.mem_normalizer_iff.mp huQ₀ _).mp
              (mul_mem p₁.1.2.1.2 (inv_mem p₂.1.2.1.2))
          have hgcomm : g * r.1 = r.1 * g := by
            have h1 := p₁.1.2.2
            have h2 := p₂.1.2.2
            have h2inv : (u * p₂.1.2.1.1)⁻¹ * r.1 = r.1 * (u * p₂.1.2.1.1)⁻¹ := by
              calc (u * p₂.1.2.1.1)⁻¹ * r.1
                  = (u * p₂.1.2.1.1)⁻¹ * (r.1 * (u * p₂.1.2.1.1)) *
                      (u * p₂.1.2.1.1)⁻¹ := by group
                _ = (u * p₂.1.2.1.1)⁻¹ * ((u * p₂.1.2.1.1) * r.1) *
                      (u * p₂.1.2.1.1)⁻¹ := by rw [← h2]
                _ = r.1 * (u * p₂.1.2.1.1)⁻¹ := by group
            dsimp only [g]
            calc (u * p₁.1.2.1.1) * (u * p₂.1.2.1.1)⁻¹ * r.1
                = (u * p₁.1.2.1.1) * (r.1 * (u * p₂.1.2.1.1)⁻¹) := by rw [mul_assoc, h2inv]
              _ = ((u * p₁.1.2.1.1) * r.1) * (u * p₂.1.2.1.1)⁻¹ := by rw [← mul_assoc]
              _ = (r.1 * (u * p₁.1.2.1.1)) * (u * p₂.1.2.1.1)⁻¹ := by rw [h1]
              _ = r.1 * ((u * p₁.1.2.1.1) * (u * p₂.1.2.1.1)⁻¹) := by rw [mul_assoc]
          have hgfix : actSignPattern cs g p₁.1.1.1 = p₁.1.1.1 := by
            have h2inv : actSignPattern cs (u * p₂.1.2.1.1)⁻¹ p₁.1.1.1 = p₁.1.1.1 := by
              calc actSignPattern cs (u * p₂.1.2.1.1)⁻¹ p₁.1.1.1
                  = actSignPattern cs (u * p₂.1.2.1.1)⁻¹
                      (actSignPattern cs (u * p₂.1.2.1.1) p₁.1.1.1) := by
                        rw [hCeq, p₂.2, ← hCeq]
                _ = p₁.1.1.1 := by rw [← actSignPattern_mul, inv_mul_cancel, actSignPattern_one]
            rw [show g = (u * p₁.1.2.1.1) * (u * p₂.1.2.1.1)⁻¹ from rfl, actSignPattern_mul,
              h2inv, p₁.2]
          obtain ⟨_, _, huniq⟩ := hst p₁.1.1.1 p₁.1.1.2 p₁.1.1.1 p₁.1.1.2
          have hg1 : g = 1 := congrArg (fun x : {a : Q₀ // a.1 * r.1 = r.1 * a.1} ↦ x.1.1)
            ((huniq ⟨⟨g, hgQ₀⟩, hgcomm⟩ hgfix).trans
              (huniq ⟨⟨1, one_mem _⟩, by simp⟩ (actSignPattern_one cs _)).symm)
          have hmul_eq : u * p₁.1.2.1.1 = u * p₂.1.2.1.1 := by
            have := congrArg (· * (u * p₂.1.2.1.1)) hg1
            simpa [g, mul_assoc] using this
          exact Subtype.ext (Subtype.ext (mul_left_cancel hmul_eq))
        · have hC' := (mem_fixedProjChambers_iff cs).mp C.2
          have hq₁C : actSignPattern cs (u * a₁.1.1) C.1 ∈ fixedProjChambers cs R φ r.1 := by
            rw [mem_fixedProjChambers_iff]
            refine ⟨actSignPattern_mem_parabolicChambers cs (hua_norm a₁.1) hC'.1, ?_⟩
            calc chamberProj cs R φ (actSignPattern cs r.1 (actSignPattern cs (u * a₁.1.1) C.1))
                = chamberProj cs R φ (actSignPattern cs (r.1 * (u * a₁.1.1)) C.1) := by
                    rw [← actSignPattern_mul]
              _ = chamberProj cs R φ (actSignPattern cs ((u * a₁.1.1) * r.1) C.1) := by
                    rw [a₁.2]
              _ = chamberProj cs R (cs.dualRepresentation (u * a₁.1.1) φ)
                    (actSignPattern cs (u * a₁.1.1) (actSignPattern cs r.1 C.1)) := by
                    rw [hua_fix a₁.1, actSignPattern_mul]
              _ = actSignPattern cs (u * a₁.1.1)
                    (chamberProj cs R φ (actSignPattern cs r.1 C.1)) :=
                    chamberProj_normalizer_equiv cs (hua_norm a₁.1) φ _
              _ = actSignPattern cs (u * a₁.1.1) C.1 := by rw [hC'.2]
          obtain ⟨b, hb_act, -⟩ := hst _ hq₁C C.1 C.2
          have hb_conj : u⁻¹ * b.1.1 * u ∈ Q₀ := by
            have := (Subgroup.mem_normalizer_iff.mp (inv_mem huQ₀) b.1.1).mp b.1.2
            simpa using this
          let a : Q₀ := ⟨(u⁻¹ * b.1.1 * u) * a₁.1.1, mul_mem hb_conj a₁.1.2⟩
          have hua_eq : u * a.1 = b.1.1 * (u * a₁.1.1) := by dsimp [a]; group
          have ha_comm : (u * a.1) * r.1 = r.1 * (u * a.1) := by
            rw [hua_eq]
            calc b.1.1 * (u * a₁.1.1) * r.1 = b.1.1 * ((u * a₁.1.1) * r.1) := by rw [mul_assoc]
              _ = b.1.1 * (r.1 * (u * a₁.1.1)) := by rw [a₁.2]
              _ = (b.1.1 * r.1) * (u * a₁.1.1) := by rw [← mul_assoc]
              _ = (r.1 * b.1.1) * (u * a₁.1.1) := by rw [b.2]
              _ = r.1 * (b.1.1 * (u * a₁.1.1)) := by rw [mul_assoc]
          have ha_fix : actSignPattern cs (u * a.1) C.1 = C.1 := by
            rw [hua_eq, actSignPattern_mul, hb_act]
          exact ⟨⟨(C, ⟨a, ha_comm⟩), ha_fix⟩, rfl⟩
      rw [Nat.card_congr (Equiv.ofBijective _ hfst_bij), card_fixedProjChambers cs hR φ hrN]
      rw [parabolicFixedCount_of_eq_bot cs hbot]
      refine Nat.card_congr ?_
      exact
        { toFun := fun b ↦
            ⟨⟨(u⁻¹ * b.1.1 * u) * a₁.1.1,
              mul_mem
                (by simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem huQ₀) b.1.1).mp b.1.2)
                a₁.1.2⟩, by
              have hua : u * ((u⁻¹ * b.1.1 * u) * a₁.1.1) = b.1.1 * (u * a₁.1.1) := by group
              dsimp only
              rw [hua]
              calc b.1.1 * (u * a₁.1.1) * r.1
                  = b.1.1 * ((u * a₁.1.1) * r.1) := by rw [mul_assoc]
                _ = b.1.1 * (r.1 * (u * a₁.1.1)) := by rw [a₁.2]
                _ = (b.1.1 * r.1) * (u * a₁.1.1) := by rw [← mul_assoc]
                _ = (r.1 * b.1.1) * (u * a₁.1.1) := by rw [b.2]
                _ = r.1 * (b.1.1 * (u * a₁.1.1)) := by rw [mul_assoc]⟩
          invFun := fun a ↦
            ⟨⟨(u * a.1.1) * (u * a₁.1.1)⁻¹, by
              have heq : (u * a.1.1) * (u * a₁.1.1)⁻¹ =
                  u * (a.1.1 * a₁.1.1⁻¹) * u⁻¹ := by group
              rw [heq]
              exact (Subgroup.mem_normalizer_iff.mp huQ₀ _).mp
                (mul_mem a.1.2 (inv_mem a₁.1.2))⟩, by
              have hinv : (u * a₁.1.1)⁻¹ * r.1 = r.1 * (u * a₁.1.1)⁻¹ := by
                calc (u * a₁.1.1)⁻¹ * r.1
                    = (u * a₁.1.1)⁻¹ * (r.1 * (u * a₁.1.1)) * (u * a₁.1.1)⁻¹ := by group
                  _ = (u * a₁.1.1)⁻¹ * ((u * a₁.1.1) * r.1) * (u * a₁.1.1)⁻¹ := by
                        rw [← a₁.2]
                  _ = r.1 * (u * a₁.1.1)⁻¹ := by group
              dsimp only
              calc (u * a.1.1) * (u * a₁.1.1)⁻¹ * r.1
                  = (u * a.1.1) * (r.1 * (u * a₁.1.1)⁻¹) := by rw [mul_assoc, hinv]
                _ = ((u * a.1.1) * r.1) * (u * a₁.1.1)⁻¹ := by rw [← mul_assoc]
                _ = (r.1 * (u * a.1.1)) * (u * a₁.1.1)⁻¹ := by rw [a.2]
                _ = r.1 * ((u * a.1.1) * (u * a₁.1.1)⁻¹) := by rw [mul_assoc]⟩
          left_inv := fun b ↦ by ext; dsimp only; group
          right_inv := fun a ↦ by ext; dsimp only; group }
    · have hempty_ca : IsEmpty {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} :=
        not_nonempty_iff.mp hca
      have hempty_lhs : IsEmpty {p : fixedProjChambers cs R φ r.1 ×
          {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} //
            actSignPattern cs (u * p.2.1.1) p.1.1 = p.1.1} :=
        ⟨fun p ↦ hempty_ca.false p.1.2⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty_lhs), Nat.card_eq_zero.mpr (Or.inl hempty_ca)]
  · have hempty_S : IsEmpty (fixedProjChambers cs R φ r.1) := by
      rw [hempty hbot]
      exact inferInstance
    have hempty_lhs : IsEmpty {p : fixedProjChambers cs R φ r.1 ×
        {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} //
          actSignPattern cs (u * p.2.1.1) p.1.1 = p.1.1} :=
      ⟨fun p ↦ hempty_S.false p.1.1⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty_lhs)

/-! ### Möbius inversion over the parabolic subgroup poset -/

private lemma card_lt_card_of_lt [Finite W] {R' R : Subgroup W} (h : R' < R) :
    Nat.card R' < Nat.card R := by
  classical
  let _ := Fintype.ofFinite W
  let s' : Finset W := Finset.univ.filter (· ∈ R')
  let s : Finset W := Finset.univ.filter (· ∈ R)
  have hss : s' ⊂ s := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ h.ne ?_⟩
    · simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h.le hx
    · ext x
      have hx := Finset.ext_iff.mp heq x
      simpa only [s', s, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  have hc' : Nat.card R' = s'.card := by
    let _ := Fintype.ofFinite R'
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x ↦ ⟨x.1, by simp [s', x.2]⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hc : Nat.card R = s.card := by
    let _ := Fintype.ofFinite R
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x ↦ ⟨x.1, by simp [s, x.2]⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hc', hc]
  exact Finset.card_lt_card hss

private lemma finite_subgroup [Finite W] : Finite (Subgroup W) :=
  Finite.of_injective (fun H : Subgroup W ↦ (H : Set W)) SetLike.coe_injective

private noncomputable def muParabolicAux [Finite W] : ℕ → Subgroup W → W → ℤ
  | 0, _, _ => 0
  | n + 1, R, q => by
      classical
      let _ := @Fintype.ofFinite (Subgroup W) finite_subgroup
      exact (parabolicFixedCount cs R q : ℤ) -
        ∑ R' ∈ Finset.univ.filter (fun R' : Subgroup W ↦
          IsParabolic cs R' ∧ R' < R ∧ q ∈ Subgroup.normalizer (R' : Set W)),
          muParabolicAux n R' q

private lemma muParabolicAux_eq [Finite W] (n : ℕ) :
    ∀ {R : Subgroup W}, Nat.card R ≤ n → ∀ q : W,
      muParabolicAux cs n R q = muParabolicAux cs (Nat.card R) R q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R hR q
    have hpos : 0 < Nat.card R := Nat.card_pos
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    conv_rhs => rw [hm]
    classical
    dsimp only [muParabolicAux]
    congr 1
    refine Finset.sum_congr rfl fun R' hR' ↦ ?_
    have hlt : Nat.card R' < Nat.card R :=
      card_lt_card_of_lt (Finset.mem_filter.mp hR').2.2.1
    have h1 := ih n' (Nat.lt_succ_self n') (by omega : Nat.card R' ≤ n') q
    have h2 := ih m (by omega : m < n' + 1) (by omega : Nat.card R' ≤ m) q
    exact h1.trans h2.symm

private noncomputable def muParabolic [Finite W] (R : Subgroup W) (q : W) : ℤ :=
  muParabolicAux cs (Nat.card R) R q

private lemma muParabolic_eq [Finite W] [Fintype (Subgroup W)] (R : Subgroup W) (q : W)
    [DecidablePred fun R' : Subgroup W ↦
      IsParabolic cs R' ∧ R' < R ∧ q ∈ Subgroup.normalizer (R' : Set W)] :
    muParabolic cs R q =
      (parabolicFixedCount cs R q : ℤ) -
        ∑ R' ∈ Finset.univ.filter (fun R' : Subgroup W ↦
          IsParabolic cs R' ∧ R' < R ∧ q ∈ Subgroup.normalizer (R' : Set W)),
          muParabolic cs R' q := by
  classical
  have hpos : 0 < Nat.card R := Nat.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  dsimp only [muParabolic]
  rw [hm]
  dsimp only [muParabolicAux]
  congr 1
  refine Finset.sum_congr (by ext x; simp) fun R' hR' ↦ ?_
  have hlt : Nat.card R' < Nat.card R :=
    card_lt_card_of_lt (Finset.mem_filter.mp hR').2.2.1
  exact muParabolicAux_eq cs m (by omega) q

private lemma parabolicFixedCount_eq_sum_mu_of_normalizer [Finite W] [Fintype (Subgroup W)]
    {R : Subgroup W} (hR : IsParabolic cs R) {q : W}
    (hq : q ∈ Subgroup.normalizer (R : Set W))
    [DecidablePred fun R' : Subgroup W ↦
      IsParabolic cs R' ∧ R' ≤ R ∧ q ∈ Subgroup.normalizer (R' : Set W)] :
    (parabolicFixedCount cs R q : ℤ) =
      ∑ R' ∈ Finset.univ.filter (fun R' : Subgroup W ↦
        IsParabolic cs R' ∧ R' ≤ R ∧ q ∈ Subgroup.normalizer (R' : Set W)),
        muParabolic cs R' q := by
  classical
  have hsplit : Finset.univ.filter (fun R' : Subgroup W ↦
      IsParabolic cs R' ∧ R' ≤ R ∧ q ∈ Subgroup.normalizer (R' : Set W)) =
    insert R (Finset.univ.filter (fun R' : Subgroup W ↦
      IsParabolic cs R' ∧ R' < R ∧ q ∈ Subgroup.normalizer (R' : Set W))) := by
    ext R'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hR', hle, hq'⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hR', hlt, hq'⟩
    · rintro (rfl | ⟨hR', hlt, hq'⟩)
      · exact ⟨hR, le_rfl, hq⟩
      · exact ⟨hR', hlt.le, hq'⟩
  have hnotmem : R ∉ Finset.univ.filter (fun R' : Subgroup W ↦
      IsParabolic cs R' ∧ R' < R ∧ q ∈ Subgroup.normalizer (R' : Set W)) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem, muParabolic_eq]
  ring

private lemma parabolicFixedCount_eq_sum_mu [Finite W] [Fintype (Subgroup W)]
    {P : Subgroup W} (hP : IsParabolic cs P) (q : W)
    [DecidablePred fun R : Subgroup W ↦
      IsParabolic cs R ∧ R ≤ P ∧ q ∈ Subgroup.normalizer (R : Set W)] :
    (parabolicFixedCount cs P q : ℤ) =
      ∑ R ∈ Finset.univ.filter (fun R : Subgroup W ↦
        IsParabolic cs R ∧ R ≤ P ∧ q ∈ Subgroup.normalizer (R : Set W)),
        muParabolic cs R q := by
  classical
  rw [← parabolicFixedCount_parabolicCore cs P q,
    parabolicFixedCount_eq_sum_mu_of_normalizer cs (isParabolic_parabolicCore cs hP q)
      (mem_normalizer_parabolicCore P q)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hR, hle, hq⟩ ↦ ⟨hR, hle.trans (parabolicCore_le P q), hq⟩,
    fun ⟨hR, hle, hq⟩ ↦ ⟨hR, le_parabolicCore_of_le_of_mem_normalizer hle hq, hq⟩⟩

/-- Partitioning a right `H`-invariant subset `S` of a finite subgroup `G` into left cosets of
`H ≤ G`. -/
private lemma sum_filter_coset_partition [Finite W] {G H : Subgroup W} [Fintype G] [Fintype H]
    (hHG : H ≤ G) (S : Set G) [DecidablePred (· ∈ S)]
    (hS : ∀ (a : G) (b : H), a ∈ S → (⟨a.1 * b.1, mul_mem a.2 (hHG b.2)⟩ : G) ∈ S)
    (f : G → ℤ) :
    let K : Subgroup G := H.comap G.subtype
    let _ := Fintype.ofFinite (G ⧸ K)
    ∑ a ∈ Finset.univ.filter (· ∈ S), f a =
      ∑ c ∈ Finset.univ.filter (fun c : G ⧸ K ↦ Quotient.out c ∈ S),
        ∑ b : H, f ⟨(Quotient.out c).1 * b.1, mul_mem (Quotient.out c).2 (hHG b.2)⟩ := by
  classical
  intro K
  let _ := Fintype.ofFinite (G ⧸ K)
  let e : (G ⧸ K) × H ≃ G :=
    { toFun := fun p ↦
        ⟨(Quotient.out p.1).1 * p.2.1, mul_mem (Quotient.out p.1).2 (hHG p.2.2)⟩
      invFun := fun a ↦
        (QuotientGroup.mk a,
          ⟨((Quotient.out (QuotientGroup.mk (s := K) a))⁻¹ * a).1, by
            have hq : (QuotientGroup.mk (s := K) (Quotient.out (QuotientGroup.mk (s := K) a)) :
                G ⧸ K) = QuotientGroup.mk (s := K) a := QuotientGroup.out_eq' _
            have hmemK : (Quotient.out (QuotientGroup.mk (s := K) a))⁻¹ * a ∈ K :=
              QuotientGroup.eq.mp hq
            exact hmemK⟩)
      left_inv := fun ⟨c, b⟩ ↦ by
        have hmk : QuotientGroup.mk (s := K)
            ⟨(Quotient.out c).1 * b.1, mul_mem (Quotient.out c).2 (hHG b.2)⟩ = c := by
          have hbK : (⟨b.1, hHG b.2⟩ : G) ∈ K := b.2
          have h1 : (⟨(Quotient.out c).1 * b.1, mul_mem (Quotient.out c).2 (hHG b.2)⟩ : G) =
              Quotient.out c * ⟨b.1, hHG b.2⟩ := rfl
          rw [h1]
          have h2 : QuotientGroup.mk (s := K) (Quotient.out c * ⟨b.1, hHG b.2⟩) =
              QuotientGroup.mk (s := K) (Quotient.out c) :=
            QuotientGroup.eq.mpr (by simpa [mul_assoc] using inv_mem hbK)
          rw [h2, QuotientGroup.out_eq']
        refine Prod.ext hmk ?_
        ext
        dsimp only
        rw [hmk]
        simp [Subgroup.coe_mul]
      right_inv := fun a ↦ by
        ext
        simp [Subgroup.coe_mul] }
  have heS : ∀ (c : G ⧸ K) (b : H), e (c, b) ∈ S ↔ Quotient.out c ∈ S := by
    intro c b
    constructor
    · intro hmem
      have hback := hS (e (c, b)) b⁻¹ hmem
      have heq : (⟨(e (c, b)).1 * (b⁻¹).1,
          mul_mem (e (c, b)).2 (hHG (b⁻¹).2)⟩ : G) = Quotient.out c := by
        ext; dsimp [e]; group
      rwa [heq] at hback
    · exact fun hc ↦ hS (Quotient.out c) b hc
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Fintype.sum_equiv e (fun p ↦ if e p ∈ S then f (e p) else 0)
    (fun a ↦ if a ∈ S then f a else 0) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : Quotient.out c ∈ S
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [(heS c b).mpr hc, ↓reduceIte]
    rfl
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [heS c b, hc, ↓reduceIte]

private lemma mem_normalizer_parabolicClosure_of_commute {g r : W} (hcomm : g * r = r * g) :
    g ∈ Subgroup.normalizer (parabolicClosure cs {r} : Set W) := by
  have hmap : Subgroup.map (MulAut.conj g).toMonoidHom (parabolicClosure cs {r}) =
      parabolicClosure cs {r} := by
    rw [← parabolicClosure_map_conj]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hy]
      calc g * r * g⁻¹ = (r * g) * g⁻¹ := by rw [hcomm]
        _ = r := by group
    · intro hx
      rw [hx]
      refine ⟨r, rfl, ?_⟩
      calc g * r * g⁻¹ = (r * g) * g⁻¹ := by rw [hcomm]
        _ = r := by group
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  · intro hgx
    rw [← hmap] at hgx
    rcases hgx with ⟨y, hy, hye⟩
    have hye' : g * y * g⁻¹ = g * x * g⁻¹ := hye
    have hyx : y = x := by
      calc y = g⁻¹ * (g * y * g⁻¹) * g := by group
        _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [hye']
        _ = x := by group
    exact hyx ▸ hy

private lemma sum_coset_muParabolic [Finite W] (n : ℕ) :
    ∀ {R Q : Subgroup W} [Fintype (Q ⊓ R : Subgroup W)] [Fintype R],
      Nat.card R ≤ n → IsParabolic cs R → IsParabolic cs Q →
      ∀ {u : W}, u ∈ Q → u ∈ Subgroup.normalizer (R : Set W) →
        ∑ a : (Q ⊓ R : Subgroup W), muParabolic cs R (u * a.1) =
          ∑ r : R,
            let _ := Classical.propDecidable
              (parabolicClosure cs {r.1} = R ∧ parabolicCore (Q ⊓ R) r.1 = ⊥)
            if parabolicClosure cs {r.1} = R ∧ parabolicCore (Q ⊓ R) r.1 = ⊥ then
              (Nat.card {a : (Q ⊓ R : Subgroup W) // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
            else 0 := by
  induction n with
  | zero =>
    intro R _ _ _ hcard
    have hpos : 0 < Nat.card R := Nat.card_pos
    omega
  | succ n ih =>
    intro R Q _ _ hcard hR hQ u huQ huN
    classical
    let _ := @Fintype.ofFinite (Subgroup W) finite_subgroup
    let Q₀ : Subgroup W := Q ⊓ R
    have hbase : ∑ a : Q₀, (parabolicFixedCount cs R (u * a.1) : ℤ) =
        ∑ r : R, (cosetCentralizerTerm cs Q₀ u r.1 : ℤ) := by
      exact_mod_cast sum_coset_parabolicFixedCount cs hR hQ huQ huN
    -- Split `τ(R, u*a) = μ(R, u*a) + ∑_{R' < R, u*a ∈ N_W(R')} μ(R', u*a)`.
    let Slt : Finset (Subgroup W) :=
      Finset.univ.filter fun R' : Subgroup W ↦ IsParabolic cs R' ∧ R' < R
    have hsplit_lhs : ∑ a : Q₀, (parabolicFixedCount cs R (u * a.1) : ℤ) =
        (∑ a : Q₀, muParabolic cs R (u * a.1)) +
          ∑ R' ∈ Slt,
            ∑ a ∈ Finset.univ.filter
                (fun a : Q₀ ↦ u * a.1 ∈ Subgroup.normalizer (R' : Set W)),
              muParabolic cs R' (u * a.1) := by
      have hterm : ∀ a : Q₀, (parabolicFixedCount cs R (u * a.1) : ℤ) =
          muParabolic cs R (u * a.1) +
            ∑ R' ∈ Slt, if u * a.1 ∈ Subgroup.normalizer (R' : Set W) then
              muParabolic cs R' (u * a.1) else 0 := by
        intro a
        rw [muParabolic_eq cs R (u * a.1), ← Finset.sum_filter, Finset.filter_filter]
        have hfeq : Finset.univ.filter (fun R' : Subgroup W ↦
              IsParabolic cs R' ∧ R' < R ∧ u * a.1 ∈ Subgroup.normalizer (R' : Set W)) =
            Finset.univ.filter (fun R' : Subgroup W ↦
              (IsParabolic cs R' ∧ R' < R) ∧ u * a.1 ∈ Subgroup.normalizer (R' : Set W)) := by
          ext R'; simp [and_assoc]
        rw [hfeq]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun R' _ ↦ ?_
      rw [Finset.sum_filter]
    -- Evaluate each `R' ∈ Slt` inner sum via coset partition and IH.
    have hlt_eval : ∀ R' ∈ Slt,
        ∑ a ∈ Finset.univ.filter
            (fun a : Q₀ ↦ u * a.1 ∈ Subgroup.normalizer (R' : Set W)),
          muParabolic cs R' (u * a.1) =
        ∑ r : R,
          if parabolicClosure cs {r.1} = R' ∧ parabolicCore Q₀ r.1 ⊓ R' = ⊥ then
            (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
          else 0 := by
      intro R' hR'mem
      obtain ⟨hR'par, hR'lt⟩ := (Finset.mem_filter.mp hR'mem).2
      have hR'card : Nat.card R' ≤ n := by
        have := card_lt_card_of_lt hR'lt
        omega
      let Q₀' : Subgroup W := Q ⊓ R'
      let _ := Fintype.ofFinite Q₀'
      let _ := Fintype.ofFinite R'
      have hle : Q₀' ≤ Q₀ := inf_le_inf_left Q hR'lt.le
      let S : Set Q₀ := {a | u * a.1 ∈ Subgroup.normalizer (R' : Set W)}
      have hSinv : ∀ (a : Q₀) (b : Q₀'),
          a ∈ S → (⟨a.1 * b.1, mul_mem a.2 (hle b.2)⟩ : Q₀) ∈ S := by
        intro a b ha
        change u * (a.1 * b.1) ∈ Subgroup.normalizer (R' : Set W)
        rw [← mul_assoc]
        exact mul_mem ha (Subgroup.le_normalizer b.2.2)
      let K : Subgroup Q₀ := Q₀'.comap Q₀.subtype
      let _ := Fintype.ofFinite (Q₀ ⧸ K)
      have hpart := sum_filter_coset_partition hle S hSinv
        (fun a : Q₀ ↦ muParabolic cs R' (u * a.1))
      dsimp only at hpart
      rw [show Finset.univ.filter (fun a : Q₀ ↦ u * a.1 ∈ Subgroup.normalizer (R' : Set W)) =
          Finset.univ.filter (· ∈ S) by rfl, hpart]
      have hcoset : ∀ c ∈ Finset.univ.filter (fun c : Q₀ ⧸ K ↦ Quotient.out c ∈ S),
          ∑ b : Q₀', muParabolic cs R' (u * ((Quotient.out c).1 * b.1)) =
            ∑ r : R',
              if parabolicClosure cs {r.1} = R' ∧ parabolicCore Q₀' r.1 = ⊥ then
                (Nat.card {b : Q₀' //
                  ((u * (Quotient.out c).1) * b.1) * r.1 =
                    r.1 * ((u * (Quotient.out c).1) * b.1)} : ℤ)
              else 0 := by
        intro c hc
        have hcS : u * (Quotient.out c).1 ∈ Subgroup.normalizer (R' : Set W) :=
          (Finset.mem_filter.mp hc).2
        have hcQ : u * (Quotient.out c).1 ∈ Q := mul_mem huQ (Quotient.out c).2.1
        have hih := ih (R := R') (Q := Q) hR'card hR'par hQ hcQ hcS
        simpa only [mul_assoc] using hih
      rw [Finset.sum_congr rfl hcoset, Finset.sum_comm]
      -- Swap to sum over `r : R` (only `r ∈ R'` can have `P(r) = R'`).
      have hcore_eq : ∀ r : R', parabolicCore Q₀' r.1 = parabolicCore Q₀ r.1 ⊓ R' := by
        intro r
        have hQ₀'_eq : Q₀' = Q₀ ⊓ R' := by
          ext x
          simp only [Q₀', Q₀, Subgroup.mem_inf]
          exact ⟨fun ⟨hxQ, hxR'⟩ ↦ ⟨⟨hxQ, hR'lt.le hxR'⟩, hxR'⟩,
            fun ⟨⟨hxQ, _⟩, hxR'⟩ ↦ ⟨hxQ, hxR'⟩⟩
        rw [hQ₀'_eq, parabolicCore_inf,
          parabolicCore_eq_self_of_mem_normalizer (Subgroup.le_normalizer r.2)]
      have hcard_sum : ∀ r : R', parabolicClosure cs {r.1} = R' →
          ∑ c ∈ Finset.univ.filter (fun c : Q₀ ⧸ K ↦ Quotient.out c ∈ S),
            (Nat.card {b : Q₀' //
              ((u * (Quotient.out c).1) * b.1) * r.1 =
                r.1 * ((u * (Quotient.out c).1) * b.1)} : ℤ) =
          (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ) := by
        intro r hPr
        have hpart2 := sum_filter_coset_partition hle S hSinv
          (fun a : Q₀ ↦ if (u * a.1) * r.1 = r.1 * (u * a.1) then (1 : ℤ) else 0)
        dsimp only at hpart2
        have hrhs : ∑ a ∈ Finset.univ.filter (· ∈ S),
            (if (u * a.1) * r.1 = r.1 * (u * a.1) then (1 : ℤ) else 0) =
            (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ) := by
          rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          let _ := Fintype.ofFinite {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)}
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
          refine Fintype.card_congr ?_
          exact
            { toFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2.2⟩
              invFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hmem := mem_normalizer_parabolicClosure_of_commute cs a.2
                rw [hPr] at hmem
                exact hmem, a.2⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [← hrhs, hpart2]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        let _ := Fintype.ofFinite {b : Q₀' //
          ((u * (Quotient.out c).1) * b.1) * r.1 = r.1 * ((u * (Quotient.out c).1) * b.1)}
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun b ↦ ⟨b.1, by
              have hb := b.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mul_assoc] at hb ⊢
              exact hb⟩
            invFun := fun b ↦ ⟨b.1, by
              have hb := b.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mul_assoc] at hb ⊢
              exact hb⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hterm_r' : ∀ r : R',
          ∑ c ∈ Finset.univ.filter (fun c : Q₀ ⧸ K ↦ Quotient.out c ∈ S),
            (if parabolicClosure cs {r.1} = R' ∧ parabolicCore Q₀' r.1 = ⊥ then
              (Nat.card {b : Q₀' //
                ((u * (Quotient.out c).1) * b.1) * r.1 =
                  r.1 * ((u * (Quotient.out c).1) * b.1)} : ℤ)
            else 0) =
          if parabolicClosure cs {r.1} = R' ∧ parabolicCore Q₀ r.1 ⊓ R' = ⊥ then
            (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
          else 0 := by
        intro r
        rw [hcore_eq r]
        split_ifs with hcond
        · exact hcard_sum r hcond.1
        · simp
      rw [Finset.sum_congr rfl fun r _ ↦ hterm_r' r]
      -- Extend the sum from `r : R'` to `r : R`.
      let emb : R' ↪ R :=
        ⟨fun r ↦ ⟨r.1, hR'lt.le r.2⟩,
          fun (a b : R') h ↦ Subtype.ext (congrArg (fun x : R ↦ x.1) h)⟩
      have hmap : ∑ r : R',
          (if parabolicClosure cs {r.1} = R' ∧ parabolicCore Q₀ r.1 ⊓ R' = ⊥ then
            (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
          else 0) =
          ∑ r ∈ Finset.univ.map emb,
            (if parabolicClosure cs {r.1} = R' ∧ parabolicCore Q₀ r.1 ⊓ R' = ⊥ then
              (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
            else 0) := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun r _ ↦ rfl
      rw [hmap]
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hrnot ↦ ?_
      split_ifs with hcond
      · exfalso
        apply hrnot
        have hrR' : r.1 ∈ R' := hcond.1 ▸ subset_parabolicClosure cs {r.1} rfl
        exact Finset.mem_map.mpr ⟨⟨r.1, hrR'⟩, Finset.mem_univ _, rfl⟩
      · rfl
    -- Now combine `hbase`, `hsplit_lhs`, and `hlt_eval`!
    rw [hsplit_lhs, Finset.sum_congr rfl hlt_eval, Finset.sum_comm] at hbase
    have hlt_sum : ∀ r : R,
        ∑ R' ∈ Slt,
          (if parabolicClosure cs {r.1} = R' ∧ parabolicCore Q₀ r.1 ⊓ R' = ⊥ then
            (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
          else 0) =
        if parabolicClosure cs {r.1} < R ∧
            parabolicCore Q₀ r.1 ⊓ parabolicClosure cs {r.1} = ⊥ then
          (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
        else 0 := by
      intro r
      have hPr_par : IsParabolic cs (parabolicClosure cs {r.1}) :=
        isParabolic_parabolicClosure cs {r.1}
      by_cases hlt : parabolicClosure cs {r.1} < R
      · have hmem : parabolicClosure cs {r.1} ∈ Slt :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPr_par, hlt⟩
        rw [Finset.sum_eq_single (parabolicClosure cs {r.1})]
        · simp [hlt]
        · intro R' _ hne
          simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      · simp only [hlt, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun R' hR'mem ↦ ?_
        have hR'lt := (Finset.mem_filter.mp hR'mem).2.2
        have hne : parabolicClosure cs {r.1} ≠ R' := fun heq ↦ hlt (heq ▸ hR'lt)
        simp [hne]
    rw [Finset.sum_congr rfl fun r _ ↦ hlt_sum r] at hbase
    have hdiff : ∑ r : R, (cosetCentralizerTerm cs Q₀ u r.1 : ℤ) -
        ∑ r : R,
          (if parabolicClosure cs {r.1} < R ∧
              parabolicCore Q₀ r.1 ⊓ parabolicClosure cs {r.1} = ⊥ then
            (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
          else 0) =
        ∑ r : R,
          if parabolicClosure cs {r.1} = R ∧ parabolicCore Q₀ r.1 = ⊥ then
            (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
          else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hPr_le : parabolicClosure cs {r.1} ≤ R :=
        (parabolicClosure_le_iff cs hR).mpr (Set.singleton_subset_iff.mpr r.2)
      dsimp only [cosetCentralizerTerm]
      rcases eq_or_lt_of_le hPr_le with hEq | hLt
      · have hinf :
            parabolicCore Q₀ r.1 ⊓ parabolicClosure cs {r.1} = parabolicCore Q₀ r.1 := by
          rw [hEq, inf_eq_left]
          exact (parabolicCore_le Q₀ r.1).trans inf_le_right
        rw [hinf]
        simp only [hEq, lt_irrefl, true_and, false_and, ↓reduceIte, sub_zero]
        split_ifs <;> simp
      · have hneq : parabolicClosure cs {r.1} ≠ R := hLt.ne
        simp only [hLt, hneq, true_and, false_and, ↓reduceIte]
        split_ifs <;> simp
    have hgoal : ∑ a : Q₀, muParabolic cs R (u * a.1) =
        ∑ r : R,
          if parabolicClosure cs {r.1} = R ∧ parabolicCore Q₀ r.1 = ⊥ then
            (Nat.card {a : Q₀ // (u * a.1) * r.1 = r.1 * (u * a.1)} : ℤ)
          else 0 := by linarith
    refine hgoal.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    split_ifs <;> rfl

private lemma sum_muParabolic_eq [Finite W] {R Q : Subgroup W}
    [Fintype Q] [Fintype R] (hR : IsParabolic cs R) (hQ : IsParabolic cs Q)
    [DecidablePred fun q : Q ↦ q.1 ∈ Subgroup.normalizer (R : Set W)] :
    ∑ q ∈ Finset.univ.filter (fun q : Q ↦ q.1 ∈ Subgroup.normalizer (R : Set W)),
        muParabolic cs R q.1 =
      ∑ r : R,
        let _ := Classical.propDecidable
          (parabolicClosure cs {r.1} = R ∧ parabolicCore (Q ⊓ R) r.1 = ⊥)
        if parabolicClosure cs {r.1} = R ∧ parabolicCore (Q ⊓ R) r.1 = ⊥ then
          (Nat.card {q : Q // q.1 * r.1 = r.1 * q.1} : ℤ)
        else 0 := by
  classical
  let Q₀ : Subgroup W := Q ⊓ R
  let _ := Fintype.ofFinite Q₀
  have hle : Q₀ ≤ Q := inf_le_left
  let S : Set Q := {q | q.1 ∈ Subgroup.normalizer (R : Set W)}
  have hSinv : ∀ (q : Q) (b : Q₀),
      q ∈ S → (⟨q.1 * b.1, mul_mem q.2 (hle b.2)⟩ : Q) ∈ S := fun q b hq ↦
    mul_mem hq (Subgroup.le_normalizer b.2.2)
  let K : Subgroup Q := Q₀.comap Q.subtype
  let _ := Fintype.ofFinite (Q ⧸ K)
  have hpart := sum_filter_coset_partition hle S hSinv (fun q : Q ↦ muParabolic cs R q.1)
  dsimp only at hpart
  rw [show Finset.univ.filter (fun q : Q ↦ q.1 ∈ Subgroup.normalizer (R : Set W)) =
      Finset.univ.filter (· ∈ S) by rfl, hpart]
  have hcoset : ∀ c ∈ Finset.univ.filter (fun c : Q ⧸ K ↦ Quotient.out c ∈ S),
      ∑ b : Q₀, muParabolic cs R ((Quotient.out c).1 * b.1) =
        ∑ r : R,
          if parabolicClosure cs {r.1} = R ∧ parabolicCore Q₀ r.1 = ⊥ then
            (Nat.card {b : Q₀ //
              ((Quotient.out c).1 * b.1) * r.1 = r.1 * ((Quotient.out c).1 * b.1)} : ℤ)
          else 0 := by
    intro c hc
    refine (sum_coset_muParabolic cs (Nat.card R) le_rfl hR hQ
      (Quotient.out c).2 (Finset.mem_filter.mp hc).2).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl hcoset, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hcond
  · have hpart2 := sum_filter_coset_partition hle S hSinv
      (fun q : Q ↦ if q.1 * r.1 = r.1 * q.1 then (1 : ℤ) else 0)
    dsimp only at hpart2
    have hrhs : ∑ q ∈ Finset.univ.filter (· ∈ S),
        (if q.1 * r.1 = r.1 * q.1 then (1 : ℤ) else 0) =
        (Nat.card {q : Q // q.1 * r.1 = r.1 * q.1} : ℤ) := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      let _ := Fintype.ofFinite {q : Q // q.1 * r.1 = r.1 * q.1}
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2.2⟩
          invFun := fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hmem := mem_normalizer_parabolicClosure_of_commute cs q.2
            rw [hcond.1] at hmem
            exact hmem, q.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← hrhs, hpart2]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let _ := Fintype.ofFinite {b : Q₀ //
      ((Quotient.out c).1 * b.1) * r.1 = r.1 * ((Quotient.out c).1 * b.1)}
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun b ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩
        invFun := fun b ↦ ⟨b.1, (Finset.mem_filter.mp b.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · simp

/-- **Parabolic fixed-chamber symmetry theorem**: for all parabolic subgroups `P, Q ≤ W` of a
finite Coxeter system `(W, B)`, `f(P, Q) = f(Q, P)`. -/
theorem parabolicFixedSum_symm [Finite W] {P Q : Subgroup W}
    (hP : IsParabolic cs P) (hQ : IsParabolic cs Q) :
    parabolicFixedSum cs P Q = parabolicFixedSum cs Q P := by
  classical
  let _ := @Fintype.ofFinite (Subgroup W) finite_subgroup
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite Q
  suffices hZ : (parabolicFixedSum cs P Q : ℤ) = (parabolicFixedSum cs Q P : ℤ) from
    Int.ofNat.inj hZ
  have hlhs : (parabolicFixedSum cs P Q : ℤ) =
      ∑ R ∈ Finset.univ.filter (fun R : Subgroup W ↦ IsParabolic cs R ∧ R ≤ P),
        ∑ q ∈ Finset.univ.filter (fun q : Q ↦ q.1 ∈ Subgroup.normalizer (R : Set W)),
          muParabolic cs R q.1 := by
    rw [parabolicFixedSum_eq_sum]
    rw [Nat.cast_sum]
    have hstep : ∀ q : Q, (parabolicFixedCount cs P q.1 : ℤ) =
        ∑ R ∈ Finset.univ.filter (fun R : Subgroup W ↦ IsParabolic cs R ∧ R ≤ P),
          if q.1 ∈ Subgroup.normalizer (R : Set W) then muParabolic cs R q.1 else 0 := by
      intro q
      rw [parabolicFixedCount_eq_sum_mu cs hP q.1, ← Finset.sum_filter, Finset.filter_filter]
      congr 1
      ext R; simp [and_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hlhs]
  have heval : ∀ R ∈ Finset.univ.filter (fun R : Subgroup W ↦ IsParabolic cs R ∧ R ≤ P),
      ∑ q ∈ Finset.univ.filter (fun q : Q ↦ q.1 ∈ Subgroup.normalizer (R : Set W)),
          muParabolic cs R q.1 =
      ∑ r : P,
        if parabolicClosure cs {r.1} = R ∧ parabolicCore (Q ⊓ R) r.1 = ⊥ then
          (Nat.card {q : Q // q.1 * r.1 = r.1 * q.1} : ℤ)
        else 0 := by
    intro R hRmem
    obtain ⟨hRpar, hRle⟩ := (Finset.mem_filter.mp hRmem).2
    let _ := Fintype.ofFinite R
    rw [sum_muParabolic_eq cs hRpar hQ]
    let emb : R ↪ P :=
      ⟨fun r ↦ ⟨r.1, hRle r.2⟩,
        fun (a b : R) h ↦ Subtype.ext (congrArg (fun x : P ↦ x.1) h)⟩
    have hmap : ∑ r : R,
        (let _ := Classical.propDecidable
          (parabolicClosure cs {r.1} = R ∧ parabolicCore (Q ⊓ R) r.1 = ⊥)
        if parabolicClosure cs {r.1} = R ∧ parabolicCore (Q ⊓ R) r.1 = ⊥ then
          (Nat.card {q : Q // q.1 * r.1 = r.1 * q.1} : ℤ)
        else 0) =
        ∑ r ∈ Finset.univ.map emb,
          (if parabolicClosure cs {r.1} = R ∧ parabolicCore (Q ⊓ R) r.1 = ⊥ then
            (Nat.card {q : Q // q.1 * r.1 = r.1 * q.1} : ℤ)
          else 0) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hval : (emb r).1 = r.1 := rfl
      rw [hval]
      split_ifs <;> rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hrnot ↦ ?_
    split_ifs with hcond
    · exfalso
      apply hrnot
      have hrR : r.1 ∈ R := hcond.1 ▸ subset_parabolicClosure cs {r.1} rfl
      exact Finset.mem_map.mpr ⟨⟨r.1, hrR⟩, Finset.mem_univ _, rfl⟩
    · rfl
  rw [Finset.sum_congr rfl heval, Finset.sum_comm]
  rw [parabolicFixedSum_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hPr_mem : parabolicClosure cs {r.1} ∈
      Finset.univ.filter (fun R : Subgroup W ↦ IsParabolic cs R ∧ R ≤ P) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isParabolic_parabolicClosure cs {r.1},
      (parabolicClosure_le_iff cs hP).mpr (Set.singleton_subset_iff.mpr r.2)⟩
  rw [Finset.sum_eq_single (parabolicClosure cs {r.1})]
  · have hcore : parabolicCore (Q ⊓ parabolicClosure cs {r.1}) r.1 =
        parabolicCore Q r.1 ⊓ parabolicClosure cs {r.1} := by
      rw [parabolicCore_inf, parabolicCore_eq_self_of_mem_normalizer
        (Subgroup.le_normalizer (subset_parabolicClosure cs {r.1} rfl))]
    simp only [true_and, hcore]
    by_cases hbot : parabolicCore Q r.1 ⊓ parabolicClosure cs {r.1} = ⊥
    · rw [parabolicFixedCount_of_eq_bot cs hbot]
      simp [hbot]
    · rw [parabolicFixedCount_of_ne_bot cs hbot]
      simp [hbot]
  · intro R _ hne
    simp [Ne.symm hne]
  · intro hnot; exact absurd hPr_mem hnot

/-! ### Evaluation of `τ(u W_J u⁻¹, q)` via minimal coset representatives -/

/-- For any `u : W`, `J : Set B`, and `q : W`, `parabolicFixedCount cs (u W_J u⁻¹) q` equals the
number of `a ∈ cs.parabolic J` such that `(u * a)⁻¹ * q⁻¹ * (u * a)` is a minimal coset
representative for `J`. -/
theorem parabolicFixedCount_conj_parabolic [Finite W] (u : W) (J : Set B) (q : W) :
    parabolicFixedCount cs (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) q =
      Nat.card {a : cs.parabolic J //
        cs.IsMinimalCosetRep J ((u * a.1)⁻¹ * q⁻¹ * (u * a.1))} := by
  obtain ⟨φ_J, hφ_J⟩ := cs.fundamentalFace_nonempty J
  obtain ⟨hφ_Jc, hφ_Jw⟩ := cs.mem_fundamentalFace.mp hφ_J
  have hφ_Jstab : cs.dualStabilizer φ_J = cs.parabolic J := by
    rw [cs.dualStabilizer_eq_parabolic hφ_Jc, hφ_Jw]
  let φ := cs.dualRepresentation u φ_J
  have hφ_stab : cs.dualStabilizer φ =
      Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J) := by
    rw [cs.dualStabilizer_dualRepresentation, hφ_Jstab]
  have hqtop : q ∈ Subgroup.normalizer ((⊤ : Subgroup W) : Set W) :=
    Subgroup.le_normalizer (Subgroup.mem_top q)
  have hcard := card_fixedProjChambers cs (isParabolic_top cs) φ hqtop
  rw [inf_top_eq, hφ_stab] at hcard
  rw [← hcard]
  -- Show `C_u := signPattern cs ⊤ (u • v₀) ∈ starChambers cs ⊤ φ`.
  let C_w (w : W) : (B →₀ ℝ) → ℤ :=
    signPattern cs ⊤ (cs.dualRepresentation w (baseDualFunctional (B := B)))
  have hCu_star : C_w u ∈ starChambers cs ⊤ φ := by
    rw [mem_starChambers_iff]
    refine ⟨signPattern_dualRepresentation_mem_parabolicChambers cs ⊤ u, ?_⟩
    ext β
    by_cases hβ : β ∈ parabolicRoots cs ⊤
    · by_cases hφ0 : φ β = 0
      · rw [chamberProj_of_mem_eq cs hβ hφ0]
      · rw [chamberProj_of_mem_ne cs hβ hφ0]
        dsimp only [C_w, φ]
        rw [signPattern_of_mem cs hβ, cs.dualRepresentation_apply, cs.dualRepresentation_apply]
        have hβgeo : β ∈ cs.geometricRoots := by rwa [parabolicRoots_top] at hβ
        have hγ : cs.geometricRepresentation u⁻¹ β ∈ cs.geometricRoots :=
          (cs.geometricRepresentation_apply_mem_geometricRoots_iff u⁻¹).mpr hβgeo
        have hφ_Jne : φ_J (cs.geometricRepresentation u⁻¹ β) ≠ 0 := by
          simpa [φ, cs.dualRepresentation_apply] using hφ0
        rcases cs.pos_or_neg_of_mem_geometricRoots hγ with hp | hn
        · have hpos : 0 < φ_J (cs.geometricRepresentation u⁻¹ β) :=
            lt_of_le_of_ne (cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hφ_Jc hp) hφ_Jne.symm
          rw [rootSign_pos hpos, rootSign_pos (baseDualFunctional_apply_pos hp)]
        · have hnn : 0 ≤ φ_J (-cs.geometricRepresentation u⁻¹ β) :=
            cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hφ_Jc (neg_pos.mpr hn)
          rw [map_neg] at hnn
          have hneg : φ_J (cs.geometricRepresentation u⁻¹ β) < 0 :=
            lt_of_le_of_ne (by linarith) hφ_Jne
          have hbneg : baseDualFunctional (cs.geometricRepresentation u⁻¹ β) < 0 := by
            have hp := baseDualFunctional_apply_pos (neg_pos.mpr hn)
            rw [map_neg] at hp; linarith
          rw [rootSign_neg hneg, rootSign_neg hbneg]
    · dsimp only [C_w]
      rw [chamberProj_of_notMem cs hβ, signPattern_of_notMem cs hβ]
  -- Characterize `starChambers cs ⊤ φ` as `{C_w (u * a.1) | a : cs.parabolic J}`.
  have hstar_char : ∀ C,
      C ∈ starChambers cs ⊤ φ ↔ ∃ a : cs.parabolic J, C = C_w (u * a.1) := by
    obtain ⟨C₀, _, hstar_iff⟩ := starChambers_eq_orbit cs (isParabolic_top cs) φ
    obtain ⟨h₀, hh₀⟩ := (hstar_iff (C_w u)).mp hCu_star
    intro C
    constructor
    · intro hC
      obtain ⟨h, hh⟩ := (hstar_iff C).mp hC
      have hmem :
          (h * h₀⁻¹).1 ∈ Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J) := by
        rw [← hφ_stab]
        exact (h * h₀⁻¹).2.1
      rcases hmem with ⟨a, haJ, haeq⟩
      have haeq' : u * a * u⁻¹ = (h * h₀⁻¹).1 := haeq
      refine ⟨⟨a, haJ⟩, ?_⟩
      have hact : actSignPattern cs (h * h₀⁻¹).1 (C_w u) = C := by
        rw [← hh₀, ← hh, Subgroup.coe_mul, Subgroup.coe_inv, actSignPattern_mul,
          ← actSignPattern_mul cs h₀.1⁻¹, inv_mul_cancel, actSignPattern_one]
      rw [← hact, ← haeq']
      dsimp only [C_w]
      have hnorm : u * a * u⁻¹ ∈ Subgroup.normalizer ((⊤ : Subgroup W) : Set W) :=
        Subgroup.le_normalizer (Subgroup.mem_top _)
      rw [actSignPattern_signPattern_normalizer cs hnorm, ← mul_apply_eq_comp, ← map_mul,
        show u * a * u⁻¹ * u = u * a by group]
    · rintro ⟨a, rfl⟩
      have hmem : u * a.1 * u⁻¹ ∈ (cs.dualStabilizer φ ⊓ ⊤ : Subgroup W) := by
        rw [inf_top_eq, hφ_stab]
        exact ⟨a.1, a.2, rfl⟩
      have hact : actSignPattern cs (u * a.1 * u⁻¹) (C_w u) = C_w (u * a.1) := by
        dsimp only [C_w]
        have hnorm : u * a.1 * u⁻¹ ∈ Subgroup.normalizer ((⊤ : Subgroup W) : Set W) :=
          Subgroup.le_normalizer (Subgroup.mem_top _)
        rw [actSignPattern_signPattern_normalizer cs hnorm, ← mul_apply_eq_comp, ← map_mul,
          show u * a.1 * u⁻¹ * u = u * a.1 by group]
      rw [← hact, ← hh₀, ← actSignPattern_mul]
      exact (hstar_iff _).mpr ⟨⟨u * a.1 * u⁻¹, hmem⟩ * h₀, rfl⟩
  -- For `a : cs.parabolic J`, characterize `C_w (u * a.1) ∈ fixedProjChambers cs ⊤ φ q`.
  have hCw_fix_iff : ∀ a : cs.parabolic J,
      C_w (u * a.1) ∈ fixedProjChambers cs ⊤ φ q ↔
        cs.IsMinimalCosetRep J ((u * a.1)⁻¹ * q⁻¹ * (u * a.1)) := by
    intro a
    let w := u * a.1
    let g := w⁻¹ * q⁻¹ * w
    have hstar : C_w w ∈ starChambers cs ⊤ φ := (hstar_char (C_w w)).mpr ⟨a, rfl⟩
    have hfix_iff_roots : C_w w ∈ fixedProjChambers cs ⊤ φ q ↔
        ∀ δ ∈ parabolicRoots cs (cs.parabolic J),
          rootSign (baseDualFunctional (cs.geometricRepresentation g δ)) =
            rootSign (baseDualFunctional δ) := by
      rw [mem_fixedProjChambers_iff]
      have hCw_mem : C_w w ∈ parabolicChambers cs ⊤ :=
        signPattern_dualRepresentation_mem_parabolicChambers cs ⊤ w
      simp only [hCw_mem, true_and]
      constructor
      · intro hfix δ hδJ
        let β := cs.geometricRepresentation w δ
        have hδgeo : δ ∈ cs.geometricRoots := ((mem_parabolicRoots_iff cs).mp hδJ).1
        have hβtop : β ∈ parabolicRoots cs ⊤ := by
          rw [parabolicRoots_top]
          exact (cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr hδgeo
        have hφ0 : φ β = 0 := by
          dsimp only [φ, β, w]
          rw [cs.dualRepresentation_apply, ← mul_apply_eq_comp, ← map_mul,
            show u⁻¹ * (u * a.1) = a.1 by group]
          have haδ : cs.geometricRepresentation a.1 δ ∈ parabolicRoots cs (cs.parabolic J) :=
            (geometricRepresentation_mem_parabolicRoots_of_normalizer cs
              (Subgroup.le_normalizer a.2)).mpr hδJ
          have haδ' :
              cs.geometricRepresentation a.1 δ ∈ parabolicRoots cs (cs.dualStabilizer φ_J) := by
            rwa [hφ_Jstab]
          rw [parabolicRoots_dualStabilizer] at haδ'
          exact haδ'.2
        have hev := congrFun hfix β
        rw [chamberProj_of_mem_eq cs hβtop hφ0, actSignPattern_apply] at hev
        have hβ'top : cs.geometricRepresentation q⁻¹ β ∈ parabolicRoots cs ⊤ := by
          rw [parabolicRoots_top]
          exact (cs.geometricRepresentation_apply_mem_geometricRoots_iff q⁻¹).mpr
            (by rwa [parabolicRoots_top] at hβtop)
        dsimp only [C_w] at hev
        rw [signPattern_of_mem cs hβ'top, signPattern_of_mem cs hβtop,
          cs.dualRepresentation_apply, cs.dualRepresentation_apply] at hev
        have h1 : cs.geometricRepresentation w⁻¹ (cs.geometricRepresentation q⁻¹ β) =
            cs.geometricRepresentation g δ := by
          dsimp only [β, g]
          simp only [map_mul, mul_apply_eq_comp, mul_assoc]
        have h2 : cs.geometricRepresentation w⁻¹ β = δ := by
          dsimp only [β]
          exact Representation.inv_self_apply cs.geometricRepresentation w δ
        rwa [h1, h2] at hev
      · intro hroots
        ext β
        by_cases hβ : β ∈ parabolicRoots cs ⊤
        · by_cases hφ0 : φ β = 0
          · rw [chamberProj_of_mem_eq cs hβ hφ0, actSignPattern_apply]
            have hβgeo : β ∈ cs.geometricRoots := by rwa [parabolicRoots_top] at hβ
            have hβ'top : cs.geometricRepresentation q⁻¹ β ∈ parabolicRoots cs ⊤ := by
              rw [parabolicRoots_top]
              exact (cs.geometricRepresentation_apply_mem_geometricRoots_iff q⁻¹).mpr hβgeo
            have hγJ :
                cs.geometricRepresentation u⁻¹ β ∈ parabolicRoots cs (cs.parabolic J) := by
              rw [← hφ_Jstab, parabolicRoots_dualStabilizer]
              exact ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff u⁻¹).mpr hβgeo,
                by simpa [φ, cs.dualRepresentation_apply] using hφ0⟩
            let δ := cs.geometricRepresentation w⁻¹ β
            have hδJ : δ ∈ parabolicRoots cs (cs.parabolic J) := by
              have hδeq : δ =
                  cs.geometricRepresentation a.1⁻¹ (cs.geometricRepresentation u⁻¹ β) := by
                dsimp only [δ, w]
                rw [mul_inv_rev, map_mul, mul_apply_eq_comp]
              rw [hδeq]
              exact (geometricRepresentation_mem_parabolicRoots_of_normalizer cs
                (Subgroup.le_normalizer (inv_mem a.2))).mpr hγJ
            dsimp only [C_w]
            rw [signPattern_of_mem cs hβ'top, signPattern_of_mem cs hβ,
              cs.dualRepresentation_apply, cs.dualRepresentation_apply]
            have h1 : cs.geometricRepresentation w⁻¹ (cs.geometricRepresentation q⁻¹ β) =
                cs.geometricRepresentation g δ := by
              dsimp only [δ, g]
              simp only [map_mul, mul_apply_eq_comp, Representation.self_inv_apply, mul_assoc]
            rw [h1]
            exact hroots δ hδJ
          · have hev := congrFun ((mem_starChambers_iff cs).mp hstar).2 β
            rw [chamberProj_of_mem_ne cs hβ hφ0] at hev ⊢
            exact hev
        · have hev := congrFun ((mem_starChambers_iff cs).mp hstar).2 β
          rw [chamberProj_of_notMem cs hβ] at hev ⊢
          exact hev
    rw [hfix_iff_roots, cs.isMinimalCosetRep_iff]
    constructor
    · intro hroots i hiJ
      have hδJ : Finsupp.single i (1 : ℝ) ∈ parabolicRoots cs (cs.parabolic J) := by
        rw [mem_parabolicRoots_parabolic_iff]
        exact ⟨cs.single_mem_geometricRoots i, CoxeterSystem.single_mem_rootSubspace hiJ⟩
      have hsign := hroots _ hδJ
      have hbase_pos : 0 < baseDualFunctional (Finsupp.single i (1 : ℝ)) :=
        baseDualFunctional_apply_pos
          (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2
      rw [rootSign_pos hbase_pos] at hsign
      rw [← cs.geometricRepresentation_single_mem_negGeometricRoots_iff]
      intro hneg
      have hlt : baseDualFunctional (cs.geometricRepresentation g (Finsupp.single i 1)) < 0 := by
        have hp := baseDualFunctional_apply_pos
          (neg_pos.mpr (cs.mem_negGeometricRoots.mp hneg).2)
        rw [map_neg] at hp; linarith
      rw [rootSign_neg hlt] at hsign
      omega
    · intro hmin δ hδJ
      have hpos_case : ∀ γ ∈ parabolicRoots cs (cs.parabolic J), 0 < γ →
          0 < baseDualFunctional (cs.geometricRepresentation g γ) := by
        intro γ hγJ hγpos
        have hγsub := ((mem_parabolicRoots_parabolic_iff cs J).mp hγJ).2
        have hγsum : γ = ∑ i ∈ γ.support, γ i • Finsupp.single i (1 : ℝ) := by
          conv_lhs => rw [← Finsupp.sum_single γ]
          rw [Finsupp.sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hγsum, map_sum, map_sum]
        have hsupp_ne : γ.support.Nonempty := by
          rw [Finsupp.support_nonempty_iff]
          exact hγpos.ne'
        refine Finset.sum_pos (fun i hi ↦ ?_) hsupp_ne
        rw [map_smul, map_smul, smul_eq_mul]
        have hγi_pos : 0 < γ i := lt_of_le_of_ne (hγpos.le i)
          (Ne.symm (Finsupp.mem_support_iff.mp hi))
        have hiJ : i ∈ J := CoxeterSystem.mem_rootSubspace_iff.mp hγsub i hi
        have hgi_root : cs.geometricRepresentation g (Finsupp.single i 1) ∈ cs.geometricRoots :=
          (cs.geometricRepresentation_apply_mem_geometricRoots_iff g).mpr
            (cs.single_mem_geometricRoots i)
        have hgi_pos : 0 < cs.geometricRepresentation g (Finsupp.single i 1) := by
          rcases cs.pos_or_neg_of_mem_geometricRoots hgi_root with hp | hn
          · exact hp
          · exfalso
            exact hmin i hiJ ((cs.geometricRepresentation_single_mem_negGeometricRoots_iff g i).mp
              (cs.mem_negGeometricRoots.mpr ⟨hgi_root, hn⟩))
        exact mul_pos hγi_pos (baseDualFunctional_apply_pos hgi_pos)
      have hδgeo : δ ∈ cs.geometricRoots := ((mem_parabolicRoots_iff cs).mp hδJ).1
      rcases cs.pos_or_neg_of_mem_geometricRoots hδgeo with hp | hn
      · rw [rootSign_pos (hpos_case δ hδJ hp), rootSign_pos (baseDualFunctional_apply_pos hp)]
      · have hmδJ : -δ ∈ parabolicRoots cs (cs.parabolic J) :=
          (neg_mem_parabolicRoots_iff cs).mpr hδJ
        have hgp := hpos_case (-δ) hmδJ (neg_pos.mpr hn)
        rw [map_neg, map_neg] at hgp
        have hbp := baseDualFunctional_apply_pos (neg_pos.mpr hn)
        rw [map_neg] at hbp
        rw [rootSign_neg (by linarith), rootSign_neg (by linarith)]
  -- Build the bijection `{a : cs.parabolic J // IsMinimalCosetRep J ...} ≃ fixedProjChambers`.
  refine Nat.card_congr ?_
  have hbij : Function.Bijective (fun a : {a : cs.parabolic J //
      cs.IsMinimalCosetRep J ((u * a.1)⁻¹ * q⁻¹ * (u * a.1))} ↦
      (⟨C_w (u * a.1.1), (hCw_fix_iff a.1).mpr a.2⟩ : fixedProjChambers cs ⊤ φ q)) := by
    refine ⟨fun a₁ a₂ heq ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
    · have hCeq : C_w (u * a₁.1.1) = C_w (u * a₂.1.1) := congrArg Subtype.val heq
      have hnorm1 : u * a₁.1.1 ∈ Subgroup.normalizer ((⊤ : Subgroup W) : Set W) :=
        Subgroup.le_normalizer (Subgroup.mem_top _)
      have hnorm2 : u * a₂.1.1 ∈ Subgroup.normalizer ((⊤ : Subgroup W) : Set W) :=
        Subgroup.le_normalizer (Subgroup.mem_top _)
      have hC1 : actSignPattern cs (u * a₁.1.1) (C_w 1) = C_w (u * a₁.1.1) := by
        dsimp only [C_w]
        rw [actSignPattern_signPattern_normalizer cs hnorm1, map_one, one_apply_eq_self]
      have hC2 : actSignPattern cs (u * a₂.1.1) (C_w 1) = C_w (u * a₁.1.1) := by
        rw [hCeq]
        dsimp only [C_w]
        rw [actSignPattern_signPattern_normalizer cs hnorm2, map_one, one_apply_eq_self]
      obtain ⟨_, _, huniq⟩ := parabolicChambers_simply_transitive cs (isParabolic_top cs)
        (signPattern_dualRepresentation_mem_parabolicChambers cs ⊤ 1)
        (signPattern_dualRepresentation_mem_parabolicChambers cs ⊤ (u * a₁.1.1))
      have hweq : u * a₁.1.1 = u * a₂.1.1 := congrArg Subtype.val
        ((huniq ⟨u * a₁.1.1, trivial⟩ hC1).trans (huniq ⟨u * a₂.1.1, trivial⟩ hC2).symm)
      exact Subtype.ext (Subtype.ext (mul_left_cancel hweq))
    · have hC' := (mem_fixedProjChambers_iff cs).mp hC
      have hstar : C ∈ starChambers cs ⊤ φ := by
        rw [mem_starChambers_iff]
        refine ⟨hC'.1, ?_⟩
        calc chamberProj cs ⊤ φ C
            = chamberProj cs ⊤ φ (chamberProj cs ⊤ φ (actSignPattern cs q C)) := by rw [hC'.2]
          _ = chamberProj cs ⊤ φ (actSignPattern cs q C) := chamberProj_idem cs ⊤ φ _
          _ = C := hC'.2
      obtain ⟨a, rfl⟩ := (hstar_char C).mp hstar
      exact ⟨⟨a, (hCw_fix_iff a).mp hC⟩, rfl⟩
  exact (Equiv.ofBijective _ hbij).symm

end ParabolicSymmetry

end PaperLib.Coxeter
