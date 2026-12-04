module

public import PaperLib.RepresentationTheory.BrauerConfiguration.CenterBasis
public import PaperLib.RepresentationTheory.BrauerConfiguration.TruncatedPruning

/-!
# Center Dimension Formula for Brauer Configuration Algebras

This module completes the formalization of Sierra's explicit free $k$-basis and combinatorial
dimension formula for the center $Z(\Lambda_\Gamma(k))$ (`Subalgebra.center k (Γ.BrauerAlgebra k)`)
of a reduced connected Brauer configuration algebra (*The dimension of the center of a Brauer
configuration algebra*, J. Algebra 510 (2018), 289–318, Theorem 4.9), extends it to truncated
configurations via truncated-angle pruning (`BrauerConfiguration.pruneTruncated`), transports all
center invariants to Green–Schroll's labeled-multiset presentation (`MultisetBrauerConfiguration`),
and evaluates concrete Brauer graph examples:

1. **Spanning and Sierra's central basis**:
   - `BrauerConfiguration.span_range_centerBasisElem_eq_top` proves that when $\Gamma$ is reduced
     and connected on a finite angle type $H$, the linearly independent central family
     `Γ.centerBasisElem k` spans `Subalgebra.center k (Γ.BrauerAlgebra k)` over any commutative
     ring $k$.
   - `BrauerConfiguration.centerBasis` constructs the resulting free $k$-basis of
     `Subalgebra.center k (Γ.BrauerAlgebra k)`, yielding `Module.Free` and `Module.Finite`
     instances (`instModuleFreeCenterBrauerAlgebra`, `instModuleFiniteCenterBrauerAlgebra`).
2. **Sierra's center dimension formula and pruning transport**:
   - `BrauerConfiguration.card_centerBasisIndex_add` and `BrauerConfiguration.card_centerBasisIndex`
     evaluate $|\mathcal{I}_Z(\Gamma)|$.
   - `BrauerConfiguration.finrank_center_brauerAlgebra` (and `finrank_center_brauerAlgebra_int`)
     prove
     $$\mathrm{finrank}_k\, Z(\Lambda_\Gamma(k)) =
       1 + \sum_{w \in \Gamma_0} \mathfrak{m}(w) + |\Gamma_1| + \#\mathrm{Loops}(Q_\Gamma)
       - |\Gamma_0| - |\mathcal{E}_\Gamma|$$
     over any nontrivial commutative ring $k$.
   - `BrauerConfiguration.finrank_center_brauerAlgebra_of_pruneTruncated` transports the center
     rank across `Γ.pruneTruncatedBrauerAlgEquiv` whenever every polygon contains at least two
     distinct non-truncated angles.
3. **Labeled-multiset formulas and concrete Brauer graph evaluations**:
   - `MultisetBrauerConfiguration.numLoops_toBrauerConfiguration`,
     `MultisetBrauerConfiguration.cardExceptionalVertices_toBrauerConfiguration`, and
     `MultisetBrauerConfiguration.finrank_center_toBrauerConfiguration` express all center
     invariants directly in terms of `M.occ` and `M.mult`.
   - `BrauerConfiguration.finrank_center_loopBrauerGraph` ($= 4$) and
     `BrauerConfiguration.finrank_center_doubleEdgeBrauerGraph` ($= 3$) compute the center rank
     on concrete connected reduced Brauer graphs.

## Main declarations

- `BrauerConfiguration.span_range_centerBasisElem_eq_top`, `BrauerConfiguration.centerBasis`,
  `BrauerConfiguration.centerBasis_def`, `BrauerConfiguration.coe_centerBasis`,
  `BrauerConfiguration.instModuleFreeCenterBrauerAlgebra`,
  `BrauerConfiguration.instModuleFiniteCenterBrauerAlgebra`.
- `BrauerConfiguration.card_centerBasisIndex_add`, `BrauerConfiguration.card_centerBasisIndex`,
  `BrauerConfiguration.finrank_center_brauerAlgebra`,
  `BrauerConfiguration.finrank_center_brauerAlgebra_int`,
  `BrauerConfiguration.finrank_center_brauerAlgebra_of_pruneTruncated`.
- `MultisetBrauerConfiguration.numLoops_toBrauerConfiguration`,
  `MultisetBrauerConfiguration.cardExceptionalVertices_toBrauerConfiguration`,
  `MultisetBrauerConfiguration.finrank_center_toBrauerConfiguration`.
- `BrauerConfiguration.finrank_center_loopBrauerGraph`,
  `BrauerConfiguration.finrank_center_doubleEdgeBrauerGraph`.
-/

public section

section CenterSpanningAndDimension

namespace BrauerConfiguration

open TauCeti

section SpanningAndBasis

variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsReduced]

private lemma properOrbit_congr {H' : Type*} {Γ' : BrauerConfiguration H'}
    {h₁ h₂ : H'} {m₁ m₂ : ℕ} (hh : h₁ = h₂) (hm : m₁ = m₂)
    (hp₁ : 0 < m₁) (hl₁ : m₁ < Γ'.specialCycleLength h₁)
    (hp₂ : 0 < m₂) (hl₂ : m₂ < Γ'.specialCycleLength h₂) :
    (BasisIndex.properOrbit h₁ m₁ hp₁ hl₁ : Γ'.BasisIndex) =
      BasisIndex.properOrbit h₂ m₂ hp₂ hl₂ := by
  subst hh; subst hm; rfl

private lemma coordLinear_idem_eq_σ {z : Γ.BrauerAlgebra k}
    (hz : z ∈ Subalgebra.center k (Γ.BrauerAlgebra k)) (h₀ : H) :
    Γ.coordLinear k (.idem (Γ.polygonOf h₀)) z =
      Γ.coordLinear k (.idem (Γ.polygonOf (Γ.σ h₀))) z := by
  classical
  cases nonempty_fintype H
  have hl₀ : 1 < Γ.specialCycleLength h₀ := Γ.two_le_specialCycleLength_of_isReduced h₀
  let b₀ : Γ.BasisIndex := .properOrbit h₀ 1 Nat.one_pos hl₀
  have hcomm : b₀.toAlgebra k * z = z * b₀.toAlgebra k :=
    (Γ.mem_center_brauerAlgebra_iff k).mp hz b₀
  have hlhs : Γ.coordLinear k b₀ (b₀.toAlgebra k * z) =
      Γ.coordLinear k (.idem (Γ.polygonOf h₀)) z := by
    conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k z]
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single (.idem (Γ.polygonOf h₀))]
    · rw [mul_smul_comm, map_smul, BasisIndex.toAlgebra_idem,
        Γ.toAlgebra_mul_vertexIdem k b₀]
      have hsrc : Γ.polygonOf h₀ = b₀.sourcePolygon := rfl
      rw [ite_eq_left hsrc, Γ.coordLinear_toAlgebra_self k b₀, smul_eq_mul, mul_one]
    · intro b' _ hb'
      rw [mul_smul_comm, map_smul]
      cases b' with
      | idem V =>
        rw [BasisIndex.toAlgebra_idem, Γ.toAlgebra_mul_vertexIdem k b₀ V]
        have hneV : V ≠ b₀.sourcePolygon := fun he ↦ hb' (congrArg BasisIndex.idem he)
        rw [ite_eq_right hneV, map_zero, smul_zero]
      | properOrbit h' m' hm'₁ hm'₂ =>
        rw [Γ.properOrbit_mul_properOrbit k]
        by_cases hmatch : h₀ = (Γ.σ ^ m') h'
        · rw [ite_eq_left hmatch]
          by_cases hsum : m' + 1 < Γ.specialCycleLength h'
          · rw [dite_eq_left hsum]
            have hne_b : b₀ ≠ .properOrbit h' (m' + 1) (by omega) hsum := by
              intro he
              have hm_eq : 1 = m' + 1 := by
                have hlen := congrArg (fun x : Γ.BasisIndex ↦ match x with
                  | .properOrbit _ len _ _ => len
                  | _ => 0) he
                exact hlen
              omega
            rw [Γ.coordLinear_toAlgebra_of_ne k hne_b, smul_zero]
          · rw [dite_eq_right hsum]
            by_cases heq : m' + 1 = Γ.specialCycleLength h'
            · rw [ite_eq_left heq, ← BasisIndex.toAlgebra_specialCycle]
              have hne_sp : b₀ ≠ .specialCycle (Γ.polygonOf h') := by
                intro he; simp [b₀] at he
              rw [Γ.coordLinear_toAlgebra_of_ne k hne_sp, smul_zero]
            · rw [ite_eq_right heq, map_zero, smul_zero]
        · rw [ite_eq_right hmatch, map_zero, smul_zero]
      | specialCycle V =>
        rw [BasisIndex.toAlgebra_specialCycle]
        have hne_idem : ∀ W : Γ.Polygon, b₀ ≠ .idem W := fun W he ↦ by simp [b₀] at he
        rw [Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem k hne_idem V, map_zero, smul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hrhs : Γ.coordLinear k b₀ (z * b₀.toAlgebra k) =
      Γ.coordLinear k (.idem (Γ.polygonOf (Γ.σ h₀))) z := by
    conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k z]
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single (.idem (Γ.polygonOf (Γ.σ h₀)))]
    · rw [smul_mul_assoc, map_smul, BasisIndex.toAlgebra_idem,
        Γ.vertexIdem_mul_toAlgebra k _ b₀]
      have htgt : Γ.polygonOf (Γ.σ h₀) = b₀.targetPolygon := by
        simp [b₀]
      rw [ite_eq_left htgt, Γ.coordLinear_toAlgebra_self k b₀, smul_eq_mul, mul_one]
    · intro b' _ hb'
      rw [smul_mul_assoc, map_smul]
      cases b' with
      | idem V =>
        rw [BasisIndex.toAlgebra_idem, Γ.vertexIdem_mul_toAlgebra k V b₀]
        have hneV : V ≠ b₀.targetPolygon := by
          simp only [b₀, BasisIndex.targetPolygon_properOrbit, pow_one]
          exact fun he ↦ hb' (congrArg BasisIndex.idem he)
        rw [ite_eq_right hneV, map_zero, smul_zero]
      | properOrbit h' m' hm'₁ hm'₂ =>
        rw [Γ.properOrbit_mul_properOrbit k]
        by_cases hmatch : h' = (Γ.σ ^ 1) h₀
        · rw [ite_eq_left hmatch]
          by_cases hsum : 1 + m' < Γ.specialCycleLength h₀
          · rw [dite_eq_left hsum]
            have hne_b : b₀ ≠ .properOrbit h₀ (1 + m') (by omega) hsum := by
              intro he
              have hm_eq : 1 = 1 + m' := congrArg (fun x : Γ.BasisIndex ↦ match x with
                | .properOrbit _ len _ _ => len
                | _ => 0) he
              omega
            rw [Γ.coordLinear_toAlgebra_of_ne k hne_b, smul_zero]
          · rw [dite_eq_right hsum]
            by_cases heq : 1 + m' = Γ.specialCycleLength h₀
            · rw [ite_eq_left heq, ← BasisIndex.toAlgebra_specialCycle]
              have hne_sp : b₀ ≠ .specialCycle (Γ.polygonOf h₀) := fun he ↦ by simp [b₀] at he
              rw [Γ.coordLinear_toAlgebra_of_ne k hne_sp, smul_zero]
            · rw [ite_eq_right heq, map_zero, smul_zero]
        · rw [ite_eq_right hmatch, map_zero, smul_zero]
      | specialCycle V =>
        rw [BasisIndex.toAlgebra_specialCycle]
        have hne_idem : ∀ W : Γ.Polygon, b₀ ≠ .idem W := fun W he ↦ by simp [b₀] at he
        rw [Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem k V hne_idem, map_zero, smul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [← hlhs, hcomm, hrhs]

private lemma coordLinear_idem_const [Γ.IsConnected] {z : Γ.BrauerAlgebra k}
    (hz : z ∈ Subalgebra.center k (Γ.BrauerAlgebra k)) (U V : Γ.Polygon) :
    Γ.coordLinear k (.idem U) z = Γ.coordLinear k (.idem V) z := by
  cases nonempty_fintype H
  have hstep : ∀ {x y : H}, Γ.AngleStep x y →
      Γ.coordLinear k (.idem (Γ.polygonOf x)) z =
        Γ.coordLinear k (.idem (Γ.polygonOf y)) z := by
    rintro x y (hs | hp)
    · obtain ⟨n, hn_lt, rfl⟩ := Γ.exists_pow_lt_valency_of_s_eq hs
      clear hn_lt hs
      induction n with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (coordLinear_idem_eq_σ k Γ hz ((Γ.σ ^ d) x))
    · rw [hp]
  have hchain : ∀ {x y : H}, Relation.ReflTransGen Γ.AngleStep x y →
      Γ.coordLinear k (.idem (Γ.polygonOf x)) z =
        Γ.coordLinear k (.idem (Γ.polygonOf y)) z := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hst ih => exact ih.trans (hstep hst)
  obtain ⟨hU, rfl⟩ := Γ.exists_polygonOf_eq U
  obtain ⟨hV, rfl⟩ := Γ.exists_polygonOf_eq V
  exact hchain (Γ.angleStep_reflTransGen_of_isConnected hU hV)

private lemma coordLinear_properOrbit_sub_one_eq_zero_of_not_loop {z : Γ.BrauerAlgebra k}
    (hz : z ∈ Subalgebra.center k (Γ.BrauerAlgebra k)) (f : H)
    (hnot_pol : Γ.polygonOf (Γ.σ f) ≠ Γ.polygonOf f) :
    Γ.coordLinear k (.properOrbit (Γ.σ f) (Γ.specialCycleLength f - 1)
      (by have := Γ.two_le_specialCycleLength_of_isReduced f; omega)
      (loopDual_lt Γ f)) z = 0 := by
  classical
  cases nonempty_fintype H
  have hlf : 2 ≤ Γ.specialCycleLength f := Γ.two_le_specialCycleLength_of_isReduced f
  let bf : Γ.BasisIndex := .properOrbit f 1 Nat.one_pos hlf
  let bd : Γ.BasisIndex := .properOrbit (Γ.σ f) (Γ.specialCycleLength f - 1)
    (by omega) (loopDual_lt Γ f)
  have hcomm : bf.toAlgebra k * z = z * bf.toAlgebra k :=
    (Γ.mem_center_brauerAlgebra_iff k).mp hz bf
  have hlhs : Γ.coordLinear k (.specialCycle (Γ.polygonOf f)) (bf.toAlgebra k * z) = 0 := by
    conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k z]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [mul_smul_comm, map_smul]
    cases b' with
    | idem V =>
      rw [BasisIndex.toAlgebra_idem, Γ.toAlgebra_mul_vertexIdem k bf V]
      by_cases hV : V = bf.sourcePolygon
      · rw [ite_eq_left hV, Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by simp [bf] at he),
          smul_zero]
      · rw [ite_eq_right hV, map_zero, smul_zero]
    | specialCycle V =>
      rw [BasisIndex.toAlgebra_specialCycle]
      have hne_idem : ∀ W : Γ.Polygon, bf ≠ .idem W := fun W he ↦ by simp [bf] at he
      rw [Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem k hne_idem V, map_zero, smul_zero]
    | properOrbit h' m' hm'₁ hm'₂ =>
      rw [Γ.properOrbit_mul_properOrbit k]
      by_cases hmatch : f = (Γ.σ ^ m') h'
      · rw [ite_eq_left hmatch]
        by_cases hsum : m' + 1 < Γ.specialCycleLength h'
        · rw [dite_eq_left hsum,
            Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), smul_zero]
        · rw [dite_eq_right hsum]
          by_cases heq : m' + 1 = Γ.specialCycleLength h'
          · have hh' : h' = Γ.σ f := by
              apply (Γ.σ ^ m').injective
              rw [← hmatch]
              calc f = (Γ.σ ^ Γ.specialCycleLength h') f := by
                    have hs : Γ.s f = Γ.s h' := by rw [hmatch, Γ.s_σ_pow]
                    have hlen : Γ.specialCycleLength h' = Γ.specialCycleLength f := by
                      rw [Γ.specialCycleLength_apply, Γ.specialCycleLength_apply, hs]
                    rw [hlen, Γ.σ_pow_specialCycleLength_apply]
                _ = (Γ.σ ^ (m' + 1)) f := by rw [heq]
                _ = (Γ.σ ^ m') (Γ.σ f) := by rw [pow_succ, Equiv.Perm.mul_apply]
            subst hh'
            rw [ite_eq_left heq, ← BasisIndex.toAlgebra_specialCycle,
              Γ.coordLinear_toAlgebra_of_ne k
                (fun he ↦ hnot_pol (BasisIndex.specialCycle.inj he).symm),
              smul_zero]
          · rw [ite_eq_right heq, map_zero, smul_zero]
      · rw [ite_eq_right hmatch, map_zero, smul_zero]
  have hrhs : Γ.coordLinear k (.specialCycle (Γ.polygonOf f)) (z * bf.toAlgebra k) =
      Γ.coordLinear k bd z := by
    conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k z]
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single bd]
    · rw [smul_mul_assoc, map_smul]
      dsimp only [bd, bf]
      rw [Γ.properOrbit_mul_properOrbit k, pow_one, ite_eq_left rfl,
        dite_eq_right (by omega), ite_eq_left (by omega),
        ← BasisIndex.toAlgebra_specialCycle, Γ.coordLinear_toAlgebra_self k,
        smul_eq_mul, mul_one]
    · intro b' _ hb'
      rw [smul_mul_assoc, map_smul]
      cases b' with
      | idem V =>
        rw [BasisIndex.toAlgebra_idem, Γ.vertexIdem_mul_toAlgebra k V bf]
        by_cases hV : V = bf.targetPolygon
        · rw [ite_eq_left hV, Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by simp [bf] at he),
            smul_zero]
        · rw [ite_eq_right hV, map_zero, smul_zero]
      | specialCycle V =>
        rw [BasisIndex.toAlgebra_specialCycle]
        have hne_idem : ∀ W : Γ.Polygon, bf ≠ .idem W := fun W he ↦ by simp [bf] at he
        rw [Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem k V hne_idem, map_zero, smul_zero]
      | properOrbit h' m' hm'₁ hm'₂ =>
        dsimp only [bf]
        rw [Γ.properOrbit_mul_properOrbit k, pow_one]
        by_cases hmatch : h' = Γ.σ f
        · subst hmatch
          rw [ite_eq_left rfl]
          by_cases hsum : 1 + m' < Γ.specialCycleLength f
          · rw [dite_eq_left hsum,
              Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), smul_zero]
          · rw [dite_eq_right hsum]
            by_cases heq : 1 + m' = Γ.specialCycleLength f
            · exfalso; apply hb'
              have hm'_eq : m' = Γ.specialCycleLength f - 1 := by omega
              subst hm'_eq; rfl
            · rw [ite_eq_right heq, map_zero, smul_zero]
        · rw [ite_eq_right hmatch, map_zero, smul_zero]
    · intro habs; exact absurd (Finset.mem_univ bd) habs
  rw [← hrhs, ← hcomm, hlhs]

private lemma coordLinear_properOrbit_step_lt {z : Γ.BrauerAlgebra k}
    (hz : z ∈ Subalgebra.center k (Γ.BrauerAlgebra k)) (f : H) {m : ℕ}
    (hm_pos : 0 < m) (hm_lt : m + 1 < Γ.specialCycleLength f) :
    Γ.coordLinear k (.properOrbit (Γ.σ f) m hm_pos
      (by rw [Γ.specialCycleLength_σ]; omega)) z =
      let _ : Decidable ((Γ.σ ^ m) f = f) := Classical.propDecidable _
      if (Γ.σ ^ m) f = f then
        Γ.coordLinear k (.properOrbit f m hm_pos (by omega)) z
      else 0 := by
  classical
  have hlf : 1 < Γ.specialCycleLength f := by omega
  let bf : Γ.BasisIndex := .properOrbit f 1 Nat.one_pos hlf
  let b_out : Γ.BasisIndex := .properOrbit f (1 + m) (by omega) (by omega)
  let b_σ : Γ.BasisIndex := .properOrbit (Γ.σ f) m hm_pos
    (by rw [Γ.specialCycleLength_σ]; omega)
  have hcomm : bf.toAlgebra k * z = z * bf.toAlgebra k :=
    (Γ.mem_center_brauerAlgebra_iff k).mp hz bf
  have hne_idem_bf : ∀ W : Γ.Polygon, bf ≠ .idem W := fun W he ↦ by simp [bf] at he
  have hne_idem_out : ∀ W : Γ.Polygon, b_out ≠ .idem W := fun W he ↦ by simp [b_out] at he
  have hrhs : Γ.coordLinear k b_out (z * bf.toAlgebra k) = Γ.coordLinear k b_σ z := by
    cases nonempty_fintype H
    conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k z]
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single b_σ]
    · rw [smul_mul_assoc, map_smul]
      dsimp only [b_σ, bf, b_out]
      rw [Γ.properOrbit_mul_properOrbit k, pow_one, ite_eq_left rfl,
        dite_eq_left (by omega), Γ.coordLinear_toAlgebra_self k, smul_eq_mul, mul_one]
    · intro b' _ hb'
      rw [smul_mul_assoc, map_smul]
      cases b' with
      | idem V =>
        rw [BasisIndex.toAlgebra_idem, Γ.vertexIdem_mul_toAlgebra k V bf]
        by_cases hV : V = bf.targetPolygon
        · rw [ite_eq_left hV]
          have hne_i : b_out ≠ bf := by
            intro he
            have : 1 + m = 1 := congrArg (fun x : Γ.BasisIndex ↦ match x with
              | .properOrbit _ len _ _ => len
              | _ => 0) he
            omega
          rw [Γ.coordLinear_toAlgebra_of_ne k hne_i, smul_zero]
        · rw [ite_eq_right hV, map_zero, smul_zero]
      | specialCycle V =>
        rw [BasisIndex.toAlgebra_specialCycle,
          Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem k V hne_idem_bf,
          map_zero, smul_zero]
      | properOrbit h' m' hm'₁ hm'₂ =>
        dsimp only [bf]
        rw [Γ.properOrbit_mul_properOrbit k, pow_one]
        by_cases hmatch : h' = Γ.σ f
        · subst hmatch
          rw [ite_eq_left rfl]
          by_cases hsum : 1 + m' < Γ.specialCycleLength f
          · rw [dite_eq_left hsum]
            have hne_out : b_out ≠ .properOrbit f (1 + m') (by omega) hsum := by
              intro he
              have hm_eq : m = m' := by
                have hlen : 1 + m = 1 + m' := congrArg (fun x : Γ.BasisIndex ↦ match x with
                  | .properOrbit _ len _ _ => len
                  | _ => 0) he
                omega
              subst hm_eq; exact hb' rfl
            rw [Γ.coordLinear_toAlgebra_of_ne k hne_out, smul_zero]
          · rw [dite_eq_right hsum]
            by_cases heq : 1 + m' = Γ.specialCycleLength f
            · rw [ite_eq_left heq, ← BasisIndex.toAlgebra_specialCycle]
              have hne_sp : b_out ≠ .specialCycle (Γ.polygonOf f) := fun he ↦ by simp [b_out] at he
              rw [Γ.coordLinear_toAlgebra_of_ne k hne_sp, smul_zero]
            · rw [ite_eq_right heq, map_zero, smul_zero]
        · rw [ite_eq_right hmatch, map_zero, smul_zero]
    · intro habs; exact absurd (Finset.mem_univ b_σ) habs
  have hlhs : Γ.coordLinear k b_out (bf.toAlgebra k * z) =
      let _ : Decidable ((Γ.σ ^ m) f = f) := Classical.propDecidable _
      if (Γ.σ ^ m) f = f then
        Γ.coordLinear k (.properOrbit f m hm_pos (by omega)) z
      else 0 := by
    cases nonempty_fintype H
    conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k z]
    rw [Finset.mul_sum, map_sum]
    by_cases hfix : (Γ.σ ^ m) f = f
    · rw [ite_eq_left hfix]
      let b_f : Γ.BasisIndex := .properOrbit f m hm_pos (by omega)
      rw [Finset.sum_eq_single b_f]
      · rw [mul_smul_comm, map_smul]
        dsimp only [bf, b_f, b_out]
        rw [Γ.properOrbit_mul_properOrbit k, hfix, ite_eq_left rfl,
          dite_eq_left (by omega)]
        have hb_eq : (BasisIndex.properOrbit f (m + 1) (by omega) (by omega) : Γ.BasisIndex) =
            BasisIndex.properOrbit f (1 + m) (by omega) (by omega) := by
          have hadd : m + 1 = 1 + m := Nat.add_comm m 1
          congr 1
        rw [hb_eq, Γ.coordLinear_toAlgebra_self k, smul_eq_mul, mul_one]
      · intro b' _ hb'
        rw [mul_smul_comm, map_smul]
        cases b' with
        | idem V =>
          rw [BasisIndex.toAlgebra_idem, Γ.toAlgebra_mul_vertexIdem k bf V]
          by_cases hV : V = bf.sourcePolygon
          · rw [ite_eq_left hV]
            have hne_i : b_out ≠ bf := by
              intro he
              have : 1 + m = 1 := congrArg (fun x : Γ.BasisIndex ↦ match x with
                | .properOrbit _ len _ _ => len
                | _ => 0) he
              omega
            rw [Γ.coordLinear_toAlgebra_of_ne k hne_i, smul_zero]
          · rw [ite_eq_right hV, map_zero, smul_zero]
        | specialCycle V =>
          rw [BasisIndex.toAlgebra_specialCycle,
            Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem k hne_idem_bf V,
            map_zero, smul_zero]
        | properOrbit h' m' hm'₁ hm'₂ =>
          dsimp only [bf]
          rw [Γ.properOrbit_mul_properOrbit k]
          by_cases hmatch : f = (Γ.σ ^ m') h'
          · rw [ite_eq_left hmatch]
            by_cases hsum : m' + 1 < Γ.specialCycleLength h'
            · rw [dite_eq_left hsum]
              have hne_out : b_out ≠ .properOrbit h' (m' + 1) (by omega) hsum := by
                intro he
                have hh' : f = h' := (BasisIndex.properOrbit.inj he).1
                have hm' : 1 + m = m' + 1 := (BasisIndex.properOrbit.inj he).2
                subst hh'
                have hm_eq : m' = m := by omega
                subst hm_eq
                exact hb' rfl
              rw [Γ.coordLinear_toAlgebra_of_ne k hne_out, smul_zero]
            · rw [dite_eq_right hsum]
              by_cases heq : m' + 1 = Γ.specialCycleLength h'
              · rw [ite_eq_left heq, ← BasisIndex.toAlgebra_specialCycle]
                have hne_sp : b_out ≠ .specialCycle (Γ.polygonOf h') :=
                  fun he ↦ by simp [b_out] at he
                rw [Γ.coordLinear_toAlgebra_of_ne k hne_sp, smul_zero]
              · rw [ite_eq_right heq, map_zero, smul_zero]
          · rw [ite_eq_right hmatch, map_zero, smul_zero]
      · intro habs; exact absurd (Finset.mem_univ b_f) habs
    · rw [ite_eq_right hfix]
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      rw [mul_smul_comm, map_smul]
      cases b' with
      | idem V =>
        rw [BasisIndex.toAlgebra_idem, Γ.toAlgebra_mul_vertexIdem k bf V]
        by_cases hV : V = bf.sourcePolygon
        · rw [ite_eq_left hV]
          have hne_i : b_out ≠ bf := by
            intro he
            have : 1 + m = 1 := congrArg (fun x : Γ.BasisIndex ↦ match x with
              | .properOrbit _ len _ _ => len
              | _ => 0) he
            omega
          rw [Γ.coordLinear_toAlgebra_of_ne k hne_i, smul_zero]
        · rw [ite_eq_right hV, map_zero, smul_zero]
      | specialCycle V =>
        rw [BasisIndex.toAlgebra_specialCycle,
          Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem k hne_idem_bf V,
          map_zero, smul_zero]
      | properOrbit h' m' hm'₁ hm'₂ =>
        dsimp only [bf]
        rw [Γ.properOrbit_mul_properOrbit k]
        by_cases hmatch : f = (Γ.σ ^ m') h'
        · rw [ite_eq_left hmatch]
          by_cases hsum : m' + 1 < Γ.specialCycleLength h'
          · rw [dite_eq_left hsum]
            have hne_out : b_out ≠ .properOrbit h' (m' + 1) (by omega) hsum := by
              intro he
              have hh' : f = h' := (BasisIndex.properOrbit.inj he).1
              have hm' : 1 + m = m' + 1 := (BasisIndex.properOrbit.inj he).2
              subst hh'
              have hm_eq : m' = m := by omega
              subst hm_eq
              exact hfix hmatch.symm
            rw [Γ.coordLinear_toAlgebra_of_ne k hne_out, smul_zero]
          · rw [dite_eq_right hsum]
            by_cases heq : m' + 1 = Γ.specialCycleLength h'
            · rw [ite_eq_left heq, ← BasisIndex.toAlgebra_specialCycle]
              have hne_sp : b_out ≠ .specialCycle (Γ.polygonOf h') :=
                fun he ↦ by simp [b_out] at he
              rw [Γ.coordLinear_toAlgebra_of_ne k hne_sp, smul_zero]
            · rw [ite_eq_right heq, map_zero, smul_zero]
        · rw [ite_eq_right hmatch, map_zero, smul_zero]
  rw [← hrhs, ← hcomm, hlhs]

private noncomputable def centerCoord (c : Γ.CenterBasisIndex)
    (z : Subalgebra.center k (Γ.BrauerAlgebra k)) : k :=
  Γ.coordLinear k (Γ.isolatingBasisIndex c) z.1

private lemma sum_centerCoord_smul_eq [Γ.IsConnected]
    (z : Subalgebra.center k (Γ.BrauerAlgebra k)) :
    (let _ := Fintype.ofFinite Γ.CenterBasisIndex
    ∑ c : Γ.CenterBasisIndex, centerCoord k Γ c z • Γ.centerBasisElem k c) = z := by
  classical
  cases nonempty_fintype H
  let _ := Fintype.ofFinite Γ.CenterBasisIndex
  apply Subtype.ext
  have hval_sum : ((∑ c : Γ.CenterBasisIndex, centerCoord k Γ c z • Γ.centerBasisElem k c :
      Subalgebra.center k (Γ.BrauerAlgebra k)) : Γ.BrauerAlgebra k) =
      ∑ c : Γ.CenterBasisIndex, centerCoord k Γ c z • Γ.centerBasisVal k c := by
    have hcoe := map_sum (Subalgebra.center k (Γ.BrauerAlgebra k)).val
      (fun c ↦ centerCoord k Γ c z • Γ.centerBasisElem k c) Finset.univ
    simpa only [Subalgebra.coe_val, map_smul, coe_centerBasisElem] using hcoe
  rw [hval_sum]
  apply (Γ.brauerBasis k).repr.injective
  ext b
  rw [brauerBasis_repr_apply, brauerBasis_repr_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  cases b with
  | idem U =>
    rw [Finset.sum_eq_single CenterBasisIndex.unit]
    · dsimp only [centerCoord]
      rw [isolatingBasisIndex_unit, centerBasisVal_unit, Γ.coordLinear_idem_one k U, mul_one]
      exact coordLinear_idem_const k Γ z.2 _ U
    · intro c' _ hc'
      cases c' with
      | unit => exact absurd rfl hc'
      | specialCycle V =>
        rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle,
          Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), mul_zero]
      | vertexPower w r =>
        rw [centerBasisVal_vertexPower, Γ.coordLinear_vertexPowerVal_idem k w r U, mul_zero]
      | loopDual h hloop hnot =>
        rw [centerBasisVal_loopDual, loopDualVal_def,
          Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  | specialCycle U =>
    rw [Finset.sum_eq_single (CenterBasisIndex.specialCycle U)]
    · dsimp only [centerCoord]
      rw [isolatingBasisIndex_specialCycle, centerBasisVal_specialCycle,
        ← BasisIndex.toAlgebra_specialCycle, Γ.coordLinear_toAlgebra_self k, mul_one]
    · intro c' _ hc'
      cases c' with
      | unit => rw [centerBasisVal_unit, Γ.coordLinear_specialCycle_one k U, mul_zero]
      | specialCycle V =>
        rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle,
          Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ hc'
            (congrArg CenterBasisIndex.specialCycle (BasisIndex.specialCycle.inj he).symm)),
          mul_zero]
      | vertexPower w r =>
        rw [centerBasisVal_vertexPower,
          Γ.coordLinear_vertexPowerVal_specialCycle k w r U, mul_zero]
      | loopDual h hloop hnot =>
        rw [centerBasisVal_loopDual, loopDualVal_def,
          Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  | properOrbit g m hm_pos hm_lt =>
    let f : H := Γ.σ.symm g
    have hσf : Γ.σ f = g := Equiv.apply_symm_apply Γ.σ g
    have hlf_eq : Γ.specialCycleLength f = Γ.specialCycleLength g := by
      dsimp only [f]; rw [Γ.specialCycleLength_apply, Γ.specialCycleLength_apply, Γ.s_σ_symm]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hm_lt) with hm_top | hm_sub
    · have hm_f : m = Γ.specialCycleLength f - 1 := hm_top.trans (by rw [hlf_eq])
      by_cases hloop : Γ.IsLoopAngle f
      · by_cases hexc : Γ.IsValencyOneHighMult (Γ.s f)
        · let w := Γ.s f
          have hv1 : Γ.valency w = 1 := hexc.1
          have hm_gt1 : 1 < Γ.m w := hexc.2
          let r : Fin (Γ.m w - 1) := ⟨Γ.m w - 2, by omega⟩
          have hlf_val : Γ.specialCycleLength f = Γ.m w := by
            dsimp only [w]; rw [Γ.specialCycleLength_apply, hv1, mul_one]
          have hm_r : m = (r.1 + 1) * Γ.valency w := by
            dsimp only [r]
            rw [hv1, mul_one, hm_f, hlf_val]
            omega
          have hsg : Γ.s g = w := by rw [← hσf, Γ.s_σ]
          rw [Finset.sum_eq_single (CenterBasisIndex.vertexPower w r)]
          · dsimp only [centerCoord]
            rw [isolatingBasisIndex_vertexPower]
            let h₀ := (Γ.s_surjective w).choose
            have hs₀ : Γ.s h₀ = w := (Γ.s_surjective w).choose_spec
            have hg_eq : g = h₀ := (s_eq_iff_eq_of_valency_eq_one (hsg.symm ▸ hv1)).mp
              (hsg.trans hs₀.symm)
            rw [centerBasisVal_vertexPower]
            have hval1 : Γ.coordLinear k (.properOrbit g m hm_pos hm_lt)
                (Γ.vertexPowerVal k w r) = 1 := by
              have hbg : (BasisIndex.properOrbit g m hm_pos hm_lt : Γ.BasisIndex) =
                  BasisIndex.properOrbit g ((r.1 + 1) * Γ.valency w)
                    (vertexPower_pos Γ w r) (vertexPower_lt Γ w r hsg) :=
                properOrbit_congr rfl hm_r _ _ _ _
              rw [hbg]
              exact Γ.coordLinear_vertexPowerVal_properOrbit_self k w r hsg
            have hbh₀ : (BasisIndex.properOrbit h₀ ((r.1 + 1) * Γ.valency w)
                (vertexPower_pos Γ w r) (vertexPower_lt Γ w r hs₀) : Γ.BasisIndex) =
                BasisIndex.properOrbit g m hm_pos hm_lt :=
              properOrbit_congr hg_eq.symm hm_r.symm _ _ _ _
            rw [hval1, mul_one, hbh₀]
          · intro c' _ hc'
            cases c' with
            | unit =>
              rw [centerBasisVal_unit, Γ.coordLinear_properOrbit_one k g m hm_pos hm_lt,
                mul_zero]
            | specialCycle V =>
              rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle,
                Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), mul_zero]
            | vertexPower w' r' =>
              rw [centerBasisVal_vertexPower]
              have hne_pair : ¬ (Γ.s g = w' ∧ m = (r'.1 + 1) * Γ.valency w') := by
                rintro ⟨hsw', hmr'⟩
                have hw' : w = w' := hsg.symm.trans hsw'
                subst hw'
                have hr' : r = r' := by
                  apply Fin.ext
                  rw [hm_r, hv1, mul_one, mul_one] at hmr'
                  omega
                subst hr'; exact hc' rfl
              rw [Γ.coordLinear_vertexPowerVal_properOrbit_of_ne k w' r' hm_pos hm_lt hne_pair,
                mul_zero]
            | loopDual h' hloop' hnot' =>
              rw [centerBasisVal_loopDual, loopDualVal_def]
              have hne_b : BasisIndex.properOrbit g m hm_pos hm_lt ≠
                  BasisIndex.properOrbit (Γ.σ h') (Γ.specialCycleLength h' - 1)
                    (loopDual_pos Γ hloop') (loopDual_lt Γ h') := by
                intro he
                have hσ_eq : g = Γ.σ h' := by cases he; rfl
                have hf_eq : f = h' := Γ.σ.injective (hσf.trans hσ_eq)
                subst hf_eq
                exact hnot' hexc
              rw [Γ.coordLinear_toAlgebra_of_ne k hne_b, mul_zero]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · rw [Finset.sum_eq_single (CenterBasisIndex.loopDual f hloop hexc)]
          · dsimp only [centerCoord]
            rw [isolatingBasisIndex_loopDual, centerBasisVal_loopDual, loopDualVal_def]
            have hb_eq : (BasisIndex.properOrbit g m hm_pos hm_lt : Γ.BasisIndex) =
                BasisIndex.properOrbit (Γ.σ f) (Γ.specialCycleLength f - 1)
                  (loopDual_pos Γ hloop) (loopDual_lt Γ f) :=
              properOrbit_congr hσf.symm hm_f _ _ _ _
            rw [hb_eq, Γ.coordLinear_toAlgebra_self k, mul_one]
          · intro c' _ hc'
            cases c' with
            | unit =>
              rw [centerBasisVal_unit, Γ.coordLinear_properOrbit_one k g m hm_pos hm_lt,
                mul_zero]
            | specialCycle V =>
              rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle,
                Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), mul_zero]
            | vertexPower w' r' =>
              rw [centerBasisVal_vertexPower]
              have hne_pair : ¬ (Γ.s g = w' ∧ m = (r'.1 + 1) * Γ.valency w') := by
                rintro ⟨hsw', hmr'⟩
                have hsf' : Γ.s f = w' := by rwa [← hσf, Γ.s_σ] at hsw'
                exact vertexPower_ne_loopDual_length Γ r' hsf' (hsf' ▸ hexc)
                  (hmr'.symm.trans hm_f)
              rw [Γ.coordLinear_vertexPowerVal_properOrbit_of_ne k w' r' hm_pos hm_lt hne_pair,
                mul_zero]
            | loopDual h' hloop' hnot' =>
              rw [centerBasisVal_loopDual, loopDualVal_def]
              have hne_b : BasisIndex.properOrbit g m hm_pos hm_lt ≠
                  BasisIndex.properOrbit (Γ.σ h') (Γ.specialCycleLength h' - 1)
                    (loopDual_pos Γ hloop') (loopDual_lt Γ h') := by
                intro he
                have hσ_eq : g = Γ.σ h' := by cases he; rfl
                have hf_eq : f = h' := Γ.σ.injective (hσf.trans hσ_eq)
                subst hf_eq
                exact hc' rfl
              rw [Γ.coordLinear_toAlgebra_of_ne k hne_b, mul_zero]
          · intro habs; exact absurd (Finset.mem_univ _) habs
      · have hnot_pol : Γ.polygonOf (Γ.σ f) ≠ Γ.polygonOf f :=
          fun hp ↦ hloop ((Γ.isLoopAngle_iff_of_isReduced f).mpr hp)
        have hrhs0 : Γ.coordLinear k (.properOrbit g m hm_pos hm_lt) z.1 = 0 := by
          have hb_eq : (BasisIndex.properOrbit g m hm_pos hm_lt : Γ.BasisIndex) =
              BasisIndex.properOrbit (Γ.σ f) (Γ.specialCycleLength f - 1)
                (by have := Γ.two_le_specialCycleLength_of_isReduced f; omega)
                (loopDual_lt Γ f) :=
            properOrbit_congr hσf.symm hm_f _ _ _ _
          rw [hb_eq]
          exact coordLinear_properOrbit_sub_one_eq_zero_of_not_loop k Γ z.2 f hnot_pol
        rw [hrhs0]
        refine Finset.sum_eq_zero fun c' _ ↦ ?_
        cases c' with
        | unit =>
          rw [centerBasisVal_unit, Γ.coordLinear_properOrbit_one k g m hm_pos hm_lt,
            mul_zero]
        | specialCycle V =>
          rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle,
            Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), mul_zero]
        | vertexPower w' r' =>
          rw [centerBasisVal_vertexPower]
          have hne_pair : ¬ (Γ.s g = w' ∧ m = (r'.1 + 1) * Γ.valency w') := by
            rintro ⟨hsw', hmr'⟩
            have hsf' : Γ.s f = w' := by rwa [← hσf, Γ.s_σ] at hsw'
            have hex : ¬ Γ.IsValencyOneHighMult w' := fun hw1 ↦
              hloop (IsValencyOneHighMult.isLoopAngle (hsf'.symm ▸ hw1))
            exact vertexPower_ne_loopDual_length Γ r' hsf' hex (hmr'.symm.trans hm_f)
          rw [Γ.coordLinear_vertexPowerVal_properOrbit_of_ne k w' r' hm_pos hm_lt hne_pair,
            mul_zero]
        | loopDual h' hloop' hnot' =>
          rw [centerBasisVal_loopDual, loopDualVal_def]
          have hne_b : BasisIndex.properOrbit g m hm_pos hm_lt ≠
              BasisIndex.properOrbit (Γ.σ h') (Γ.specialCycleLength h' - 1)
                (loopDual_pos Γ hloop') (loopDual_lt Γ h') := by
            intro he
            have hσ_eq : g = Γ.σ h' := by cases he; rfl
            have hf_eq : f = h' := Γ.σ.injective (hσf.trans hσ_eq)
            subst hf_eq
            exact hloop hloop'
          rw [Γ.coordLinear_toAlgebra_of_ne k hne_b, mul_zero]
    · have hm_lt_f : m + 1 < Γ.specialCycleLength f := by omega
      have hstep := coordLinear_properOrbit_step_lt k Γ z.2 f hm_pos hm_lt_f
      have hb_g : (BasisIndex.properOrbit g m hm_pos hm_lt : Γ.BasisIndex) =
          BasisIndex.properOrbit (Γ.σ f) m hm_pos
            (by rw [Γ.specialCycleLength_σ]; omega) :=
        properOrbit_congr hσf.symm rfl _ _ _ _
      by_cases hdvd : Γ.valency (Γ.s g) ∣ m
      · let w := Γ.s g
        obtain ⟨q, hmq⟩ := hdvd
        have hq_pos : 0 < q := by
          rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hqp
          · simp at hmq; omega
          · exact hqp
        have hq_lt : q < Γ.m w := by
          have hv_pos := Γ.valency_pos w
          have hlt_mul : q * Γ.valency w < Γ.m w * Γ.valency w := by
            have hsc : Γ.specialCycleLength g = Γ.m w * Γ.valency w := Γ.specialCycleLength_apply g
            rw [mul_comm q, ← hmq, ← hsc]
            exact hm_lt
          exact (Nat.mul_lt_mul_right hv_pos).mp hlt_mul
        let r : Fin (Γ.m w - 1) := ⟨q - 1, by omega⟩
        have hm_r : m = (r.1 + 1) * Γ.valency w := by
          dsimp only [r]
          rw [Nat.sub_add_cancel hq_pos, mul_comm, hmq]
        rw [Finset.sum_eq_single (CenterBasisIndex.vertexPower w r)]
        · dsimp only [centerCoord]
          rw [isolatingBasisIndex_vertexPower]
          let h₀ := (Γ.s_surjective w).choose
          have hs₀ : Γ.s h₀ = w := (Γ.s_surjective w).choose_spec
          rw [centerBasisVal_vertexPower]
          have hsg : Γ.s g = w := rfl
          have hval1 : Γ.coordLinear k (.properOrbit g m hm_pos hm_lt)
              (Γ.vertexPowerVal k w r) = 1 := by
            have hbg : (BasisIndex.properOrbit g m hm_pos hm_lt : Γ.BasisIndex) =
                BasisIndex.properOrbit g ((r.1 + 1) * Γ.valency w)
                  (vertexPower_pos Γ w r) (vertexPower_lt Γ w r hsg) :=
              properOrbit_congr rfl hm_r _ _ _ _
            rw [hbg]
            exact Γ.coordLinear_vertexPowerVal_properOrbit_self k w r hsg
          rw [hval1, mul_one]
          have horb_const : ∀ (n : ℕ) (x : H) (hsx : Γ.s x = w),
              Γ.coordLinear k (.properOrbit ((Γ.σ ^ n) x) m hm_pos
                (by rw [Γ.specialCycleLength_σ_pow, Γ.specialCycleLength_apply, hsx, ← hsg,
                      ← Γ.specialCycleLength_apply]; exact hm_lt)) z.1 =
              Γ.coordLinear k (.properOrbit x m hm_pos
                (by rw [Γ.specialCycleLength_apply, hsx, ← hsg, ← Γ.specialCycleLength_apply];
                    exact hm_lt)) z.1 := by
            intro n x hsx
            induction n with
            | zero => simp
            | succ d ih =>
              let y := (Γ.σ ^ d) x
              have hsy : Γ.s y = w := by dsimp only [y]; rw [Γ.s_σ_pow, hsx]
              have hm_lt_y : m + 1 < Γ.specialCycleLength y := by
                rw [Γ.specialCycleLength_apply, hsy, ← hsg, ← Γ.specialCycleLength_apply]
                omega
              have hfix_y : (Γ.σ ^ m) y = y := by
                rw [Γ.σ_pow_apply_eq_self_iff y m, hsy]
                exact ⟨q, hmq⟩
              have hst := coordLinear_properOrbit_step_lt k Γ z.2 y hm_pos hm_lt_y
              rw [ite_eq_left hfix_y] at hst
              have hpow : (Γ.σ ^ (d + 1)) x = Γ.σ y := by rw [pow_succ', Equiv.Perm.mul_apply]
              have hb_eq1 : (BasisIndex.properOrbit ((Γ.σ ^ (d + 1)) x) m hm_pos
                  (by rw [Γ.specialCycleLength_σ_pow, Γ.specialCycleLength_apply, hsx, ← hsg,
                        ← Γ.specialCycleLength_apply]; exact hm_lt) : Γ.BasisIndex) =
                  BasisIndex.properOrbit (Γ.σ y) m hm_pos
                    (by rw [Γ.specialCycleLength_σ]; omega) :=
                properOrbit_congr hpow rfl _ _ _ _
              rw [hb_eq1, hst, ih]
          obtain ⟨n, _, hn_eq⟩ := Γ.exists_pow_lt_valency_of_s_eq (hs₀.trans hsg.symm)
          have hinst := horb_const n h₀ hs₀
          have hb_eq_g : (BasisIndex.properOrbit ((Γ.σ ^ n) h₀) m hm_pos
              (by rw [Γ.specialCycleLength_σ_pow, Γ.specialCycleLength_apply, hs₀, ← hsg,
                    ← Γ.specialCycleLength_apply]; exact hm_lt) : Γ.BasisIndex) =
              BasisIndex.properOrbit g m hm_pos hm_lt :=
            properOrbit_congr hn_eq rfl _ _ _ _
          have hb_eq_h₀ : (BasisIndex.properOrbit h₀ m hm_pos
              (by rw [Γ.specialCycleLength_apply, hs₀, ← hsg, ← Γ.specialCycleLength_apply];
                  exact hm_lt) : Γ.BasisIndex) =
              BasisIndex.properOrbit h₀ ((r.1 + 1) * Γ.valency w)
                (vertexPower_pos Γ w r) (vertexPower_lt Γ w r hs₀) :=
            properOrbit_congr rfl hm_r _ _ _ _
          rw [hb_eq_g, hb_eq_h₀] at hinst
          exact hinst.symm
        · intro c' _ hc'
          cases c' with
          | unit =>
            rw [centerBasisVal_unit, Γ.coordLinear_properOrbit_one k g m hm_pos hm_lt,
              mul_zero]
          | specialCycle V =>
            rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle,
              Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), mul_zero]
          | vertexPower w' r' =>
            rw [centerBasisVal_vertexPower]
            have hne_pair : ¬ (Γ.s g = w' ∧ m = (r'.1 + 1) * Γ.valency w') := by
              rintro ⟨rfl, hmr'⟩
              have hr_eq : r = r' := by
                apply Fin.ext
                have hv_pos := Γ.valency_pos (Γ.s g)
                have := Nat.eq_of_mul_eq_mul_right hv_pos (hm_r.symm.trans hmr')
                omega
              subst hr_eq; exact hc' rfl
            rw [Γ.coordLinear_vertexPowerVal_properOrbit_of_ne k w' r' hm_pos hm_lt hne_pair,
              mul_zero]
          | loopDual h' hloop' hnot' =>
            rw [centerBasisVal_loopDual, loopDualVal_def]
            have hne_b : BasisIndex.properOrbit g m hm_pos hm_lt ≠
                BasisIndex.properOrbit (Γ.σ h') (Γ.specialCycleLength h' - 1)
                  (loopDual_pos Γ hloop') (loopDual_lt Γ h') := by
              intro he
              have hg' : g = Γ.σ h' := by cases he; rfl
              have hm' : m = Γ.specialCycleLength h' - 1 := by cases he; rfl
              rw [hg', Γ.specialCycleLength_σ] at hm_sub
              omega
            rw [Γ.coordLinear_toAlgebra_of_ne k hne_b, mul_zero]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · have hnot_fix : (Γ.σ ^ m) f ≠ f := by
          intro hfix
          apply hdvd
          have hsf : Γ.s f = Γ.s g := by dsimp only [f]; rw [Γ.s_σ_symm]
          rw [← hsf]
          exact (Γ.σ_pow_apply_eq_self_iff f m).mp hfix
        have hrhs0 : Γ.coordLinear k (.properOrbit g m hm_pos hm_lt) z.1 = 0 := by
          rw [hb_g, hstep, ite_eq_right hnot_fix]
        rw [hrhs0]
        refine Finset.sum_eq_zero fun c' _ ↦ ?_
        cases c' with
        | unit =>
          rw [centerBasisVal_unit, Γ.coordLinear_properOrbit_one k g m hm_pos hm_lt, mul_zero]
        | specialCycle V =>
          rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle,
            Γ.coordLinear_toAlgebra_of_ne k (fun he ↦ by cases he), mul_zero]
        | vertexPower w' r' =>
          rw [centerBasisVal_vertexPower]
          have hne_pair : ¬ (Γ.s g = w' ∧ m = (r'.1 + 1) * Γ.valency w') := by
            rintro ⟨rfl, hmr'⟩
            exact hdvd ⟨r'.1 + 1, by rw [hmr', mul_comm]⟩
          rw [Γ.coordLinear_vertexPowerVal_properOrbit_of_ne k w' r' hm_pos hm_lt hne_pair,
            mul_zero]
        | loopDual h' hloop' hnot' =>
          rw [centerBasisVal_loopDual, loopDualVal_def]
          have hne_b : BasisIndex.properOrbit g m hm_pos hm_lt ≠
              BasisIndex.properOrbit (Γ.σ h') (Γ.specialCycleLength h' - 1)
                (loopDual_pos Γ hloop') (loopDual_lt Γ h') := by
            intro he
            have hg' : g = Γ.σ h' := by cases he; rfl
            have hm' : m = Γ.specialCycleLength h' - 1 := by cases he; rfl
            rw [hg', Γ.specialCycleLength_σ] at hm_sub
            omega
          rw [Γ.coordLinear_toAlgebra_of_ne k hne_b, mul_zero]

/-- When $\Gamma$ is reduced and connected on a finite angle type $H$, the elements
`Γ.centerBasisElem k` span `Subalgebra.center k (Γ.BrauerAlgebra k)` over any commutative ring
$k$. -/
theorem span_range_centerBasisElem_eq_top [Γ.IsConnected] :
    Submodule.span k (Set.range (Γ.centerBasisElem k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  let _ := Fintype.ofFinite Γ.CenterBasisIndex
  rw [← sum_centerCoord_smul_eq k Γ z]
  exact Submodule.sum_mem _ fun c _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- **Sierra's free $k$-basis of the center of a reduced connected Brauer configuration algebra**:
for any reduced connected Brauer configuration $\Gamma$ on a finite angle type $H$ and any
commutative ring $k$, `BrauerConfiguration.centerBasisElem` forms a free $k$-basis of
`Subalgebra.center k (Γ.BrauerAlgebra k)`. -/
@[expose] noncomputable def centerBasis [Γ.IsConnected] :
    Module.Basis Γ.CenterBasisIndex k (Subalgebra.center k (Γ.BrauerAlgebra k)) :=
  Module.Basis.mk (Γ.linearIndependent_centerBasisElem k)
    (Γ.span_range_centerBasisElem_eq_top k).ge

/-- Definitional unfolding of `BrauerConfiguration.centerBasis`. -/
lemma centerBasis_def [Γ.IsConnected] :
    Γ.centerBasis k =
      Module.Basis.mk (Γ.linearIndependent_centerBasisElem k)
        (Γ.span_range_centerBasisElem_eq_top k).ge :=
  rfl

/-- Coercion of `BrauerConfiguration.centerBasis` equals `BrauerConfiguration.centerBasisElem`. -/
@[simp, grind =]
theorem coe_centerBasis [Γ.IsConnected] :
    ⇑(Γ.centerBasis k) = Γ.centerBasisElem k :=
  Module.Basis.coe_mk _ _

/-- Over any commutative ring $k$, the center `Subalgebra.center k (Γ.BrauerAlgebra k)` of a
reduced connected Brauer configuration algebra is a free $k$-module. -/
instance instModuleFreeCenterBrauerAlgebra [Γ.IsConnected] :
    Module.Free k (Subalgebra.center k (Γ.BrauerAlgebra k)) :=
  Module.Free.of_basis (Γ.centerBasis k)

/-- Over any commutative ring $k$, the center `Subalgebra.center k (Γ.BrauerAlgebra k)` of a
reduced connected Brauer configuration algebra is a finitely generated $k$-module. -/
instance instModuleFiniteCenterBrauerAlgebra [Γ.IsConnected] :
    Module.Finite k (Subalgebra.center k (Γ.BrauerAlgebra k)) :=
  Module.Finite.of_basis (Γ.centerBasis k)

end SpanningAndBasis

section CenterDimensionFormulas

variable {H : Type*}

/-- **Exact additive cardinality identity for `CenterBasisIndex`**: on any finite decidable angle
type $H$ with decidable $\psi$,
$$|\mathcal{I}_Z(\Gamma)| + |\Gamma_0| + |\mathcal{E}_\Gamma| =
  1 + \sum_{w \in \Gamma_0} \mathfrak{m}(w) + |\Gamma_1| + \#\mathrm{Loops}(Q_\Gamma).$$ -/
theorem card_centerBasisIndex_add [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] :
    Fintype.card Γ.CenterBasisIndex + Fintype.card Γ.Vertex + Γ.cardExceptionalVertices =
      1 + (∑ w : Γ.Vertex, Γ.m w) + Fintype.card Γ.Polygon + Γ.numLoops := by
  rw [Fintype.card_congr Γ.centerBasisIndexEquiv, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  have hsum_m : (∑ w : Γ.Vertex, (Γ.m w - 1)) + Fintype.card Γ.Vertex =
      ∑ w : Γ.Vertex, Γ.m w := by
    rw [show Fintype.card Γ.Vertex = ∑ _w : Γ.Vertex, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (Γ.one_le_m w)
  have hloops_split :
      Fintype.card {h : H // Γ.IsLoopAngle h ∧ ¬ Γ.IsValencyOneHighMult (Γ.s h)} +
        Γ.cardExceptionalVertices = Γ.numLoops := by
    rw [cardExceptionalVertices_def, numLoops_def, Fintype.card_congr Γ.exceptionalVertexAngleEquiv]
    let eSplit : {h : H // Γ.IsLoopAngle h} ≃
        {h : H // Γ.IsLoopAngle h ∧ ¬ Γ.IsValencyOneHighMult (Γ.s h)} ⊕
          {h : H // Γ.IsValencyOneHighMult (Γ.s h)} :=
      { toFun := fun x ↦
          if hx : Γ.IsValencyOneHighMult (Γ.s x.1) then .inr ⟨x.1, hx⟩
          else .inl ⟨x.1, x.2, hx⟩
        invFun := fun s ↦ match s with
          | .inl y => ⟨y.1, y.2.1⟩
          | .inr y => ⟨y.1, y.2.isLoopAngle⟩
        left_inv := fun x ↦ by
          dsimp only
          by_cases hx : Γ.IsValencyOneHighMult (Γ.s x.1)
          · rw [dite_eq_left hx]
          · rw [dite_eq_right hx]
        right_inv := fun s ↦ by
          dsimp only
          rcases s with ⟨h, hl, hn⟩ | ⟨h, hx⟩
          · rw [dite_eq_right hn]
          · rw [dite_eq_left hx] }
    rw [Fintype.card_congr eSplit, Fintype.card_sum]
  omega

/-- Subtracted cardinality formula for `BrauerConfiguration.CenterBasisIndex`. -/
theorem card_centerBasisIndex [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] :
    Fintype.card Γ.CenterBasisIndex =
      1 + (∑ w : Γ.Vertex, Γ.m w) + Fintype.card Γ.Polygon + Γ.numLoops
        - Fintype.card Γ.Vertex - Γ.cardExceptionalVertices := by
  have hadd := Γ.card_centerBasisIndex_add
  omega

/-- **Sierra's center dimension formula (Theorem 4.9)**: for any reduced connected Brauer
configuration $\Gamma$ on a finite decidable angle type $H$ and any nontrivial commutative ring $k$
(in particular, any field $K$), the free $k$-rank of `Subalgebra.center k (Γ.BrauerAlgebra k)`
equals
$$1 + \sum_{w \in \Gamma_0} \mathfrak{m}(w) + |\Gamma_1| + \#\mathrm{Loops}(Q_\Gamma)
  - |\Gamma_0| - |\mathcal{E}_\Gamma|.$$ -/
theorem finrank_center_brauerAlgebra (k : Type*) [CommRing k] [Nontrivial k]
    [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r]
    [Γ.IsReduced] [Γ.IsConnected] :
    Module.finrank k (Subalgebra.center k (Γ.BrauerAlgebra k)) =
      1 + (∑ w : Γ.Vertex, Γ.m w) + Fintype.card Γ.Polygon + Γ.numLoops
        - Fintype.card Γ.Vertex - Γ.cardExceptionalVertices := by
  rw [Module.finrank_eq_card_basis (Γ.centerBasis k), Γ.card_centerBasisIndex]

/-- Specialization of Sierra's center rank formula over $\mathbb{Z}$. -/
theorem finrank_center_brauerAlgebra_int [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] [Γ.IsReduced] [Γ.IsConnected] :
    Module.finrank ℤ (Subalgebra.center ℤ (Γ.BrauerAlgebra ℤ)) =
      1 + (∑ w : Γ.Vertex, Γ.m w) + Fintype.card Γ.Polygon + Γ.numLoops
        - Fintype.card Γ.Vertex - Γ.cardExceptionalVertices :=
  Γ.finrank_center_brauerAlgebra ℤ

/-- **Truncated-pruning center rank formula**: when every polygon of a connected Brauer
configuration $\Gamma$ on a finite angle type $H$ contains at least two distinct non-truncated
angles, the algebra isomorphism `Γ.pruneTruncatedBrauerAlgEquiv hpoly k` yields an exact formula
for `Module.finrank k (Subalgebra.center k (Γ.BrauerAlgebra k))` in terms of
`Γ.pruneTruncated hpoly`. -/
theorem finrank_center_brauerAlgebra_of_pruneTruncated (k : Type*) [CommRing k] [Nontrivial k]
    [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r]
    [Γ.IsConnected]
    (hpoly : ∀ U : Γ.Polygon, ∃ h₁ h₂ : H,
      h₁ ≠ h₂ ∧ Γ.polygonOf h₁ = U ∧ Γ.polygonOf h₂ = U ∧
        ¬ Γ.IsTruncated (Γ.s h₁) ∧ ¬ Γ.IsTruncated (Γ.s h₂)) :
    let Γ' := Γ.pruneTruncated hpoly
    let _ : DecidableRel Γ'.ψ.r := fun a b ↦
      decidable_of_iff (Γ.ψ a.1 b.1) (by rw [Γ.pruneTruncated_def]; rfl)
    Module.finrank k (Subalgebra.center k (Γ.BrauerAlgebra k)) =
      1 + (∑ w : Γ'.Vertex, Γ'.m w) + Fintype.card Γ'.Polygon + Γ'.numLoops
        - Fintype.card Γ'.Vertex - Γ'.cardExceptionalVertices := by
  classical
  intro Γ' _
  have : Γ'.IsReduced := ⟨fun w ↦ Γ.not_isTruncated_pruneTruncated hpoly w⟩
  have hcongr : Subalgebra.center k (Γ'.BrauerAlgebra k) ≃ₗ[k]
      Subalgebra.center k (Γ.BrauerAlgebra k) :=
    (Subalgebra.centerCongr (Γ.pruneTruncatedBrauerAlgEquiv hpoly k)).toLinearEquiv
  rw [← hcongr.finrank_eq]
  exact Γ'.finrank_center_brauerAlgebra k

end CenterDimensionFormulas

end BrauerConfiguration

section MultisetAndConcreteExamples

namespace MultisetBrauerConfiguration

open BrauerConfiguration

variable {Γ₀ Γ₁ : Type*}

/-- Number of loop angles in `M.toBrauerConfiguration` expressed directly on `M.HalfEdge`. -/
theorem numLoops_toBrauerConfiguration [Fintype Γ₀] [DecidableEq Γ₀] [Fintype Γ₁]
    [DecidableEq Γ₁] (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    let _ : DecidableRel M.toBrauerConfiguration.ψ.r :=
      fun a b ↦ inferInstanceAs (Decidable (a.1 = b.1))
    M.toBrauerConfiguration.numLoops =
      Fintype.card {e : M.HalfEdge // ¬ M.IsTruncated (M.edgeVertex e) ∧
        M.edgePolygon (M.cyclicPerm e) = M.edgePolygon e} := by
  classical
  intro _
  rw [BrauerConfiguration.numLoops_def]
  let eLoop :
      {h : M.HalfEdge // M.toBrauerConfiguration.IsLoopAngle h} ≃
        {e : M.HalfEdge // ¬ M.IsTruncated (M.edgeVertex e) ∧
          M.edgePolygon (M.cyclicPerm e) = M.edgePolygon e} :=
    { toFun := fun x ↦
        ⟨x.1, (M.isTruncated_toBrauerConfiguration_iff _).not.mp x.2.1,
          congrArg M.polygonEquiv x.2.2⟩
      invFun := fun y ↦
        ⟨y.1, (M.isTruncated_toBrauerConfiguration_iff _).not.mpr y.2.1,
          M.polygonEquiv.injective y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr eLoop

/-- Number of exceptional valency-$1$ vertices in `M.toBrauerConfiguration` expressed directly on
$\Gamma_0$. -/
theorem cardExceptionalVertices_toBrauerConfiguration [Fintype Γ₀] [DecidableEq Γ₀] [Fintype Γ₁]
    [DecidableEq Γ₁] (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.cardExceptionalVertices =
      Fintype.card {u : Γ₀ // (∑ V : Γ₁, M.occ V u) = 1 ∧ 1 < M.mult u} := by
  classical
  rw [BrauerConfiguration.cardExceptionalVertices_def]
  let eExc :
      {w : M.toBrauerConfiguration.Vertex // M.toBrauerConfiguration.IsValencyOneHighMult w} ≃
        {u : Γ₀ // (∑ V : Γ₁, M.occ V u) = 1 ∧ 1 < M.mult u} :=
    { toFun := fun w ↦
        ⟨M.vertexEquiv w.1,
          by rw [← M.toBrauerConfiguration_valency w.1]; exact w.2.1,
          by rw [← M.toBrauerConfiguration_m_vertexEquiv_symm, M.vertexEquiv.symm_apply_apply];
              exact w.2.2⟩
      invFun := fun u ↦
        ⟨M.vertexEquiv.symm u.1,
          by rw [M.toBrauerConfiguration_valency, M.vertexEquiv.apply_symm_apply]; exact u.2.1,
          by rw [M.toBrauerConfiguration_m_vertexEquiv_symm]; exact u.2.2⟩
      left_inv := fun w ↦ Subtype.ext (M.vertexEquiv.symm_apply_apply w.1)
      right_inv := fun u ↦ Subtype.ext (M.vertexEquiv.apply_symm_apply u.1) }
  exact Fintype.card_congr eExc

/-- Sierra's center dimension formula transported to a reduced connected labeled-multiset Brauer
configuration `M`. -/
theorem finrank_center_toBrauerConfiguration (k : Type*) [CommRing k] [Nontrivial k]
    [Fintype Γ₀] [DecidableEq Γ₀] [Fintype Γ₁] [DecidableEq Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) [M.IsReduced] [M.toBrauerConfiguration.IsConnected] :
    let _ : DecidableRel M.toBrauerConfiguration.ψ.r :=
      fun a b ↦ inferInstanceAs (Decidable (a.1 = b.1))
    Module.finrank k (Subalgebra.center k (M.toBrauerConfiguration.BrauerAlgebra k)) =
      1 + (∑ u : Γ₀, M.mult u) + Fintype.card Γ₁ + M.toBrauerConfiguration.numLoops
        - Fintype.card Γ₀ - M.toBrauerConfiguration.cardExceptionalVertices := by
  classical
  intro _
  rw [M.toBrauerConfiguration.finrank_center_brauerAlgebra k]
  have hsum_m : ∑ w : M.toBrauerConfiguration.Vertex, M.toBrauerConfiguration.m w =
      ∑ u : Γ₀, M.mult u := by
    have hpt : ∀ w : M.toBrauerConfiguration.Vertex,
        M.toBrauerConfiguration.m w = M.mult (M.vertexEquiv w) := fun w ↦ by
      rw [← M.toBrauerConfiguration_m_vertexEquiv_symm (M.vertexEquiv w),
        M.vertexEquiv.symm_apply_apply]
    simp_rw [hpt]
    exact M.vertexEquiv.sum_comp M.mult
  rw [hsum_m, Fintype.card_congr M.vertexEquiv, Fintype.card_congr M.polygonEquiv]

end MultisetBrauerConfiguration

namespace BrauerConfiguration

/-- `loopBrauerGraph` has no truncated vertices (`BrauerConfiguration.IsReduced`). -/
instance instIsReducedLoopBrauerGraph : loopBrauerGraph.IsReduced where
  forall_not_isTruncated w := by
    obtain ⟨h, rfl⟩ := loopBrauerGraph.s_surjective w
    exact loopBrauerGraph.not_isTruncated_of_apply_ne (by fin_cases h <;> decide)

/-- Over any nontrivial commutative ring $k$, the center of `loopBrauerGraph.BrauerAlgebra k`
has free $k$-rank $4$ (`1 + 1 + 1 + 2 - 1 - 0 = 4`). -/
theorem finrank_center_loopBrauerGraph (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (Subalgebra.center k (loopBrauerGraph.BrauerAlgebra k)) = 4 := by
  classical
  rw [loopBrauerGraph.finrank_center_brauerAlgebra k]
  have hV : Fintype.card loopBrauerGraph.Vertex = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨loopBrauerGraph.s 0, fun w ↦ ?_⟩
    obtain ⟨h, rfl⟩ := loopBrauerGraph.s_surjective w
    exact loopBrauerGraph_s_eq h
  have hP : Fintype.card loopBrauerGraph.Polygon = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨loopBrauerGraph.polygonOf 0, fun U ↦ ?_⟩
    obtain ⟨h, rfl⟩ := loopBrauerGraph.exists_polygonOf_eq U
    exact loopBrauerGraph_polygonOf_eq h
  have hm : ∑ w : loopBrauerGraph.Vertex, loopBrauerGraph.m w = 1 := by
    simp [loopBrauerGraph_m, hV]
  have hL : loopBrauerGraph.numLoops = 2 := by
    rw [numLoops_def, Fintype.card_congr
      (Equiv.subtypeUnivEquiv fun h : Fin 2 ↦
        ⟨loopBrauerGraph.not_isTruncated_of_isReduced (loopBrauerGraph.s h),
          (loopBrauerGraph_polygonOf_eq _).trans (loopBrauerGraph_polygonOf_eq h).symm⟩),
      Fintype.card_fin]
  have hE : loopBrauerGraph.cardExceptionalVertices = 0 := by
    rw [cardExceptionalVertices_def, Fintype.card_eq_zero_iff]
    refine ⟨fun w ↦ ?_⟩
    have hm1 := w.2.2
    have hmeq : loopBrauerGraph.m w.1 = 1 := loopBrauerGraph_m w.1
    omega
  rw [hV, hP, hm, hL, hE]

/-- `doubleEdgeBrauerGraph` has no truncated vertices (`BrauerConfiguration.IsReduced`). -/
instance instIsReducedDoubleEdgeBrauerGraph : doubleEdgeBrauerGraph.IsReduced where
  forall_not_isTruncated w := by
    obtain ⟨h, rfl⟩ := doubleEdgeBrauerGraph.s_surjective w
    exact doubleEdgeBrauerGraph.not_isTruncated_of_apply_ne (by fin_cases h <;> decide)

/-- Over any nontrivial commutative ring $k$, the center of `doubleEdgeBrauerGraph.BrauerAlgebra k`
has free $k$-rank $3$ (`1 + 2 + 2 + 0 - 2 - 0 = 3`). -/
theorem finrank_center_doubleEdgeBrauerGraph (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (Subalgebra.center k (doubleEdgeBrauerGraph.BrauerAlgebra k)) = 3 := by
  classical
  rw [doubleEdgeBrauerGraph.finrank_center_brauerAlgebra k]
  let eV : doubleEdgeBrauerGraph.Vertex ≃ Fin 2 :=
    { toFun := fun w ↦
        if w = doubleEdgeBrauerGraph.s 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then doubleEdgeBrauerGraph.s 0 else doubleEdgeBrauerGraph.s 1
      left_inv := fun w ↦ by
        obtain ⟨h, rfl⟩ := doubleEdgeBrauerGraph.s_surjective w
        fin_cases h
        · simp
        · simp [show doubleEdgeBrauerGraph.s 1 ≠ doubleEdgeBrauerGraph.s 0 from
            fun hs ↦ absurd ((doubleEdgeBrauerGraph_s_eq_iff 1 0).mp hs) (by decide)]
        · have h20 : doubleEdgeBrauerGraph.s 2 = doubleEdgeBrauerGraph.s 0 :=
            (doubleEdgeBrauerGraph_s_eq_iff 2 0).mpr (Or.inr (by decide))
          simp [h20]
        · have h31 : doubleEdgeBrauerGraph.s 3 = doubleEdgeBrauerGraph.s 1 :=
            (doubleEdgeBrauerGraph_s_eq_iff 3 1).mpr (Or.inr (by decide))
          have h10 : doubleEdgeBrauerGraph.s 1 ≠ doubleEdgeBrauerGraph.s 0 :=
            fun hs ↦ absurd ((doubleEdgeBrauerGraph_s_eq_iff 1 0).mp hs) (by decide)
          simp [h31, h10]
      right_inv := fun i ↦ by
        fin_cases i
        · simp
        · have h10 : doubleEdgeBrauerGraph.s 1 ≠ doubleEdgeBrauerGraph.s 0 :=
            fun hs ↦ absurd ((doubleEdgeBrauerGraph_s_eq_iff 1 0).mp hs) (by decide)
          simp [h10] }
  let eP : doubleEdgeBrauerGraph.Polygon ≃ Fin 2 :=
    { toFun := fun U ↦ if U = doubleEdgeBrauerGraph.polygonOf 0 then 0 else 1
      invFun := fun i ↦
        if i = 0 then doubleEdgeBrauerGraph.polygonOf 0 else doubleEdgeBrauerGraph.polygonOf 2
      left_inv := fun U ↦ by
        obtain ⟨h, rfl⟩ := doubleEdgeBrauerGraph.exists_polygonOf_eq U
        fin_cases h
        · simp
        · have h10 : doubleEdgeBrauerGraph.polygonOf 1 = doubleEdgeBrauerGraph.polygonOf 0 :=
            (doubleEdgeBrauerGraph_polygonOf_eq_iff 1 0).mpr (Or.inr (by decide))
          simp [h10]
        · have h20 : doubleEdgeBrauerGraph.polygonOf 2 ≠ doubleEdgeBrauerGraph.polygonOf 0 :=
            fun hp ↦ absurd ((doubleEdgeBrauerGraph_polygonOf_eq_iff 2 0).mp hp) (by decide)
          simp [h20]
        · have h32 : doubleEdgeBrauerGraph.polygonOf 3 = doubleEdgeBrauerGraph.polygonOf 2 :=
            (doubleEdgeBrauerGraph_polygonOf_eq_iff 3 2).mpr (Or.inr (by decide))
          have h20 : doubleEdgeBrauerGraph.polygonOf 2 ≠ doubleEdgeBrauerGraph.polygonOf 0 :=
            fun hp ↦ absurd ((doubleEdgeBrauerGraph_polygonOf_eq_iff 2 0).mp hp) (by decide)
          simp [h32, h20]
      right_inv := fun i ↦ by
        fin_cases i
        · simp
        · have h20 : doubleEdgeBrauerGraph.polygonOf 2 ≠ doubleEdgeBrauerGraph.polygonOf 0 :=
            fun hp ↦ absurd ((doubleEdgeBrauerGraph_polygonOf_eq_iff 2 0).mp hp) (by decide)
          simp [h20] }
  have hV : Fintype.card doubleEdgeBrauerGraph.Vertex = 2 := by
    rw [Fintype.card_congr eV, Fintype.card_fin]
  have hP : Fintype.card doubleEdgeBrauerGraph.Polygon = 2 := by
    rw [Fintype.card_congr eP, Fintype.card_fin]
  have hm : ∑ w : doubleEdgeBrauerGraph.Vertex, doubleEdgeBrauerGraph.m w = 2 := by
    have hm1 : ∀ w : doubleEdgeBrauerGraph.Vertex, doubleEdgeBrauerGraph.m w = 1 :=
      fun _ ↦ rfl
    simp [hm1, hV]
  have hL : doubleEdgeBrauerGraph.numLoops = 0 := by
    rw [numLoops_def, Fintype.card_eq_zero_iff]
    refine ⟨fun x ↦ ?_⟩
    rcases x with ⟨h, _, hp⟩
    rw [doubleEdgeBrauerGraph_polygonOf_eq_iff] at hp
    have hnot : ¬ (h = doubleEdgeBrauerGraph.σ h ∨
        h = (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))
          (doubleEdgeBrauerGraph.σ h)) := by
      fin_cases h <;> decide
    exact hnot hp
  have hE : doubleEdgeBrauerGraph.cardExceptionalVertices = 0 := by
    rw [cardExceptionalVertices_def, Fintype.card_eq_zero_iff]
    refine ⟨fun w ↦ ?_⟩
    have hm1 : doubleEdgeBrauerGraph.m w.1 = 1 := rfl
    have hgt := w.2.2
    omega
  rw [hV, hP, hm, hL, hE]

end BrauerConfiguration

end MultisetAndConcreteExamples

end CenterSpanningAndDimension
