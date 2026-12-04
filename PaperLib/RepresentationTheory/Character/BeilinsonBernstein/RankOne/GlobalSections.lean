module

public import PaperLib.RepresentationTheory.Character.BeilinsonBernstein.InfinitesimalCharacter
public import PaperLib.RepresentationTheory.Character.BeilinsonBernstein.RankOne.ChartOperators

/-!
# Rank-One Beilinson–Bernstein Global-Section Faithfulness

For `𝔤 = 𝔰𝔩₂(K) = LieAlgebra.SpecialLinear.sl (Fin 2) K` over a characteristic-zero field `K`,
with standard basis `(e, f, h)`, Casimir element `Ω = h² + 2h + 4fe`, and Verma central character
`χ_λ = TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)`, this
module establishes the characteristic-zero faithfulness of the rank-one Beilinson–Bernstein
global-section homomorphism and its algebraic consequences for the central reduction
`U_{χ_λ}(𝔰𝔩₂(K))`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom`: rank-one Beilinson–Bernstein
  global-section `K`-algebra homomorphism `U_{χ_λ}(𝔰𝔩₂(K)) →ₐ[K] Module.End K K[X]`.
* `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionWeylHom`: codomain restriction of
  `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom` into
  `PaperLib.Polynomial.weylAlgebra K`.
* `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionMvWeylHom`: rank-one Beilinson–Bernstein
  global-section embedding into `MvPolynomial.weylAlgebra K Unit`.

## Main results

* `PaperLib.LieAlgebra.SpecialLinear.vermaCentralCharacter_slTwoWeight_slTwoOmegaCenter`,
  `PaperLib.LieAlgebra.SpecialLinear.adjoin_slTwoOmegaCenter_eq_top`,
  `PaperLib.LieAlgebra.SpecialLinear.mem_centralKernelIdeal_slTwoWeight_iff`: Verma central
  character evaluation, polynomial generation of `Z_K(U(𝔰𝔩₂(K)))`, and principal-ideal
  presentation of `PaperLib.Algebra.centralKernelIdeal χ_lam`.
* `PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom_eq_zero_iff_exists_mul`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom_eq_zero_iff_mem_centralKernelIdeal`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom_coe_center`,
  `PaperLib.LieAlgebra.SpecialLinear.commutant_sl2ChartE_sl2ChartH`: kernel identification
  `ker(ρ̃_λ) = I_{χ_λ}`, central specialization, and commutant characterization of `(E_λ, H_λ)`.
* `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom_mk`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom_ιCentralReduction`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom_injective`,
  `PaperLib.LieAlgebra.SpecialLinear.coe_sl2BBGlobalSectionWeylHom_apply`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionWeylHom_injective`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionMvWeylHom_apply`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionMvWeylHom_injective`: evaluation formulas
  and injectivity of the global-section embeddings.
* `PaperLib.LieAlgebra.SpecialLinear.instNoZeroDivisorsCentralReductionSl2`,
  `PaperLib.LieAlgebra.SpecialLinear.instIsDomainCentralReductionSl2`,
  `PaperLib.LieAlgebra.SpecialLinear.exists_mul_ne_mul_centralReduction_sl2`,
  `PaperLib.LieAlgebra.SpecialLinear.center_centralReduction_sl2_eq_bot`: domain property,
  noncommutativity, and scalar center `⊥` of `U_{χ_λ}(𝔰𝔩₂(K))`.

## References

* R. Hotta, K. Takeuchi, and T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*,
  Progress in Mathematics 236, Birkhäuser, 2008. DOI: `10.1007/978-0-8176-4523-6`.
* J. Dixmier, *Enveloping Algebras*, Graduate Studies in Mathematics 11, American Mathematical
  Society, 1996. DOI: `10.1090/gsm/011`.
-/

public section

namespace PaperLib.LieAlgebra.SpecialLinear

open _root_.LieAlgebra.SpecialLinear _root_.Polynomial _root_.Algebra
  _root_.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section FaithfulnessGeneral

variable {K : Type*} [Field K] [CharZero K]

/-- Verma central character value `χ_λ(Ω) = λ(λ + 2)` at `TauCeti.slTwoWeight lam`. -/
theorem vermaCentralCharacter_slTwoWeight_slTwoOmegaCenter (lam : K) :
    TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)
      (TauCeti.slTwoOmegaCenter K) = lam * (lam + 2) := by
  rw [TauCeti.vermaCentralCharacter_slTwoOmegaCenter, TauCeti.slTwoWeight_slTwoCartanGenerator]
  ring

private noncomputable def sl2EvalH :
    K[X] →ₐ[K] UniversalEnvelopingAlgebra K (sl (Fin 2) K) :=
  Polynomial.aeval (UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2))

omit [CharZero K] in
private theorem sl2ChartEnvelopingHom_sl2EvalH (lam : K) (p : K[X]) (k : ℕ) :
    sl2ChartEnvelopingHom lam (sl2EvalH p) (Polynomial.X ^ k) =
      p.eval (lam - 2 * (k : K)) • Polynomial.X ^ k := by
  have hpow : ∀ m : ℕ, (sl2ChartH lam ^ m) (Polynomial.X ^ k) =
      (lam - 2 * (k : K)) ^ m • Polynomial.X ^ k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, sl2ChartH_X_pow, smul_smul, ← pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial m r =>
    rw [← C_mul_X_pow_eq_monomial]
    have hmap : sl2ChartEnvelopingHom lam (sl2EvalH (C r * Polynomial.X ^ m)) =
        r • sl2ChartH lam ^ m := by
      rw [sl2EvalH, map_mul, aeval_C, map_pow, aeval_X, map_mul, AlgHom.commutes, map_pow,
        sl2ChartEnvelopingHom_ι, sl2ChartLieHom_slFinTwoBasis_two, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    rw [hmap, LinearMap.smul_apply, hpow m, eval_mul, eval_C, eval_pow, eval_X, mul_smul]

omit [CharZero K] in
private theorem h_mul_f_sl2 :
    UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2) *
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) =
      UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) *
        (UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2) - 2) := by
  have hlie := (UniversalEnvelopingAlgebra.ι K).map_lie
    (TauCeti.slFinTwoBasis K 2) (TauCeti.slFinTwoBasis K 1)
  rw [TauCeti.lie_slFinTwoBasis_two_one, LieRing.of_associative_ring_bracket, map_neg, map_smul,
    show ((2 : K) • UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1)) =
      UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) * 2 by
      rw [Algebra.smul_def, Algebra.commutes, map_ofNat]] at hlie
  rw [mul_sub, sub_eq_iff_eq_add.mp hlie.symm, sub_eq_add_neg, add_comm]

omit [CharZero K] in
private theorem sl2EvalH_mul_f_pow (p : K[X]) (a : ℕ) :
    sl2EvalH p * UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) ^ a =
      UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) ^ a *
        sl2EvalH (p.comp (Polynomial.X - C (2 * (a : K)))) := by
  have hstep : ∀ r : K[X],
      sl2EvalH r * UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) =
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) *
          sl2EvalH (r.comp (Polynomial.X - C 2)) := by
    have hpow : ∀ m : ℕ, UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2) ^ m *
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) =
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) *
          (UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2) - 2) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, mul_assoc, h_mul_f_sl2, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    intro r; induction r using Polynomial.induction_on' with
    | add f g hf hg => rw [add_comp, map_add, map_add, add_mul, mul_add, hf, hg]
    | monomial m c =>
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp]
      dsimp only [sl2EvalH]
      rw [map_mul, map_mul, aeval_C, map_pow, aeval_X, map_pow, map_sub, aeval_X, aeval_C,
        map_ofNat, mul_assoc, hpow m, ← mul_assoc, Algebra.commutes c, mul_assoc]
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', ← mul_assoc, hstep p, mul_assoc, ih, ← mul_assoc, ← pow_succ', comp_assoc]
    have hcomp_eq : ((Polynomial.X - C 2 : K[X])).comp (Polynomial.X - C (2 * (a : K))) =
        Polynomial.X - C (2 * ((a + 1 : ℕ) : K)) := by
      rw [sub_comp, X_comp, C_comp, sub_sub,
        show (C 2 : K[X]) = C (2 : K) from map_ofNat C 2, ← C_add]
      exact congrArg (fun c : K ↦ Polynomial.X - C c) (by push_cast; ring)
    rw [hcomp_eq]

private theorem four_e_mul_f_eq_omega_add (lam : K) :
    UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 0) *
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) =
      (4 : K)⁻¹ • (TauCeti.slTwoOmega K - algebraMap K _ (lam * (lam + 2))) +
        sl2EvalH ((4 : K)⁻¹ • (C (lam * (lam + 2)) - Polynomial.X ^ 2 + C 2 * Polynomial.X)) := by
  have hef : UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 0) *
      UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) =
      UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) *
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 0) +
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2) := by
    have hlie := (UniversalEnvelopingAlgebra.ι K).map_lie
      (TauCeti.slFinTwoBasis K 0) (TauCeti.slFinTwoBasis K 1)
    rw [TauCeti.lie_slFinTwoBasis_zero_one, LieRing.of_associative_ring_bracket] at hlie
    exact sub_eq_iff_eq_add'.mp hlie.symm
  have hrhs :
      sl2EvalH ((4 : K)⁻¹ • (C (lam * (lam + 2)) - Polynomial.X ^ 2 + C 2 * Polynomial.X)) =
        (4 : K)⁻¹ • (algebraMap K _ (lam * (lam + 2)) -
          UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2) *
            UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2) +
          (2 : K) • UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 2)) := by
    simp [sl2EvalH, sq, Algebra.smul_def]
  rw [hef, hrhs, TauCeti.slTwoOmega_def]; module

private noncomputable def sl2ReducedForm (P Q : ℕ →₀ K[X]) :
    UniversalEnvelopingAlgebra K (sl (Fin 2) K) :=
  P.sum (fun a p ↦
      UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) ^ (a + 1) * sl2EvalH p) +
    Q.sum (fun b q ↦ UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 0) ^ b * sl2EvalH q)

omit [CharZero K] in
private theorem sl2ReducedForm_add (P₁ P₂ Q₁ Q₂ : ℕ →₀ K[X]) :
    sl2ReducedForm (P₁ + P₂) (Q₁ + Q₂) = sl2ReducedForm P₁ Q₁ + sl2ReducedForm P₂ Q₂ := by
  simp only [sl2ReducedForm]
  rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by rw [map_add, mul_add]),
    Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by rw [map_add, mul_add])]; abel

omit [CharZero K] in
private theorem sl2ReducedForm_smul (c : K) (P Q : ℕ →₀ K[X]) :
    sl2ReducedForm (c • P) (c • Q) = c • sl2ReducedForm P Q := by
  simp only [sl2ReducedForm, smul_add]
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_smul_index' (by simp),
    Finsupp.smul_sum, Finsupp.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
    simp only [AlgHom.map_smul_of_tower, mul_smul_comm]

private theorem exists_sl2ReducedForm_mod_omega (lam : K)
    (u : UniversalEnvelopingAlgebra K (sl (Fin 2) K)) :
    ∃ (P Q : ℕ →₀ K[X]) (w : UniversalEnvelopingAlgebra K (sl (Fin 2) K)),
      u = sl2ReducedForm P Q + w * (TauCeti.slTwoOmega K - algebraMap K _ (lam * (lam + 2))) := by
  set δ : UniversalEnvelopingAlgebra K (sl (Fin 2) K) :=
    TauCeti.slTwoOmega K - algebraMap K _ (lam * (lam + 2))
  have hδ_center : δ ∈ Subalgebra.center K _ :=
    Subalgebra.sub_mem _ TauCeti.slTwoOmega_mem_center (Subalgebra.algebraMap_mem _ _)
  let S : Submodule K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) :=
    { carrier := {v | ∃ (P Q : ℕ →₀ K[X]) (w : _), v = sl2ReducedForm P Q + w * δ}
      zero_mem' := ⟨0, 0, 0, by simp [sl2ReducedForm]⟩
      add_mem' := fun ⟨P₁, Q₁, w₁, h₁⟩ ⟨P₂, Q₂, w₂, h₂⟩ ↦
        ⟨P₁ + P₂, Q₁ + Q₂, w₁ + w₂, by rw [h₁, h₂, sl2ReducedForm_add, add_mul]; abel⟩
      smul_mem' := fun c _ ⟨P, Q, w, h⟩ ↦
        ⟨c • P, c • Q, c • w, by rw [h, smul_add, sl2ReducedForm_smul, smul_mul_assoc]⟩ }
  have hmon : ∀ m : ℕ, ∀ (b a : ℕ) (p : K[X]), min b a = m →
      UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 0) ^ b *
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) ^ a * sl2EvalH p ∈ S := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro b a p hmin; rcases b with _ | b'
      · rcases a with _ | a'
        · exact ⟨0, Finsupp.single 0 p, 0, by simp [sl2ReducedForm]⟩
        · exact ⟨Finsupp.single a' p, 0, 0, by simp [sl2ReducedForm]⟩
      · rcases a with _ | a'
        · exact ⟨0, Finsupp.single (b' + 1) p, 0, by simp [sl2ReducedForm]⟩
        · set eU := UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 0)
          set fU := UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1)
          set r₀ : K[X] := (4 : K)⁻¹ • (C (lam * (lam + 2)) - Polynomial.X ^ 2 + C 2 * Polynomial.X)
          set q : K[X] := r₀.comp (Polynomial.X - C (2 * (a' : K)))
          obtain ⟨P, Q, w, hred⟩ := ih (min b' a') (by omega) b' a' (q * p) rfl
          have hstep : eU ^ (b' + 1) * fU ^ (a' + 1) * sl2EvalH p =
              eU ^ b' * (eU * fU) * (fU ^ a' * sl2EvalH p) := by
            rw [pow_succ eU b', pow_succ' fU a']; noncomm_ring
          rw [hstep, four_e_mul_f_eq_omega_add lam, mul_add, add_mul]
          have hterm2 : eU ^ b' * sl2EvalH r₀ * (fU ^ a' * sl2EvalH p) =
              eU ^ b' * fU ^ a' * sl2EvalH (q * p) := by
            calc eU ^ b' * sl2EvalH r₀ * (fU ^ a' * sl2EvalH p)
                = eU ^ b' * (sl2EvalH r₀ * fU ^ a') * sl2EvalH p := by noncomm_ring
              _ = eU ^ b' * (fU ^ a' * sl2EvalH q) * sl2EvalH p := by rw [sl2EvalH_mul_f_pow]
              _ = eU ^ b' * fU ^ a' * (sl2EvalH q * sl2EvalH p) := by noncomm_ring
              _ = eU ^ b' * fU ^ a' * sl2EvalH (q * p) := by rw [← map_mul]
          have hterm1 : eU ^ b' * ((4 : K)⁻¹ • δ) * (fU ^ a' * sl2EvalH p) =
              ((4 : K)⁻¹ • (eU ^ b' * (fU ^ a' * sl2EvalH p))) * δ := by
            have hc := (Subalgebra.mem_center_iff.mp hδ_center) (fU ^ a' * sl2EvalH p)
            rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]; congr 1
            calc eU ^ b' * δ * (fU ^ a' * sl2EvalH p)
                = eU ^ b' * (δ * (fU ^ a' * sl2EvalH p)) := by noncomm_ring
              _ = eU ^ b' * ((fU ^ a' * sl2EvalH p) * δ) := by rw [← hc]
              _ = eU ^ b' * (fU ^ a' * sl2EvalH p) * δ := by noncomm_ring
          change _ ∈ S; rw [hterm1, hterm2, hred]
          exact ⟨P, Q, w + (4 : K)⁻¹ • (eU ^ b' * (fU ^ a' * sl2EvalH p)), by rw [add_mul]; abel⟩
  have htop : S = ⊤ := by
    rw [_root_.eq_top_iff, ← (TauCeti.slFinTwoBasis K).pbwBasis.span_eq, Submodule.span_le]
    rintro _ ⟨n, rfl⟩; let c : Fin 3 → ℕ := Finsupp.equivFunOnFinite n
    rw [← Finsupp.equivFunOnFinite.symm_apply_apply n, Module.Basis.pbwBasis_eq_prod_pow_fin]
    have hfin : ((List.finRange 3).map fun i ↦
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K i) ^ c i).prod =
        UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 0) ^ c 0 *
          UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) ^ c 1 *
          sl2EvalH (Polynomial.X ^ c 2) := by simp [List.finRange_succ, sl2EvalH, mul_assoc]
    exact hfin ▸ hmon _ (c 0) (c 1) (Polynomial.X ^ c 2) rfl
  exact (htop ▸ Submodule.mem_top : u ∈ S)

private theorem sl2ReducedForm_eq_zero_of_map_eq_zero {lam : K} {P Q : ℕ →₀ K[X]}
    (h0 : sl2ChartEnvelopingHom lam (sl2ReducedForm P Q) = 0) : P = 0 ∧ Q = 0 := by
  have happ : ∀ k : ℕ,
      (∑ a ∈ P.support, ((P a).eval (lam - 2 * (k : K)) *
          ∏ j ∈ Finset.range (a + 1), (((k + j : ℕ) : K) - lam)) •
          (Polynomial.X ^ (k + (a + 1)) : K[X])) +
        (∑ b ∈ Q.support, ((Q b).eval (lam - 2 * (k : K)) *
          ∏ j ∈ Finset.range b, -((k - j : ℕ) : K)) •
          (Polynomial.X ^ (k - b) : K[X])) = 0 := fun k ↦ by
    have hk := LinearMap.congr_fun h0 (Polynomial.X ^ k)
    rw [sl2ReducedForm, map_add, Finsupp.sum, Finsupp.sum, map_sum, map_sum, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.zero_apply] at hk
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
      (Finset.sum_congr rfl fun b _ ↦ ?_)).symm.trans hk
    · have h1 : sl2ChartEnvelopingHom lam
          (UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 1) ^ (a + 1) * sl2EvalH (P a)) =
          sl2ChartF lam ^ (a + 1) * sl2ChartEnvelopingHom lam (sl2EvalH (P a)) := by
        rw [map_mul, map_pow, sl2ChartEnvelopingHom_ι, sl2ChartLieHom_slFinTwoBasis_one]
      rw [h1, mul_apply_eq_comp, sl2ChartEnvelopingHom_sl2EvalH, map_smul, sl2ChartF_pow_X_pow,
        smul_smul]
    · have h0' : sl2ChartEnvelopingHom lam
          (UniversalEnvelopingAlgebra.ι K (TauCeti.slFinTwoBasis K 0) ^ b * sl2EvalH (Q b)) =
          sl2ChartE ^ b * sl2ChartEnvelopingHom lam (sl2EvalH (Q b)) := by
        rw [map_mul, map_pow, sl2ChartEnvelopingHom_ι, sl2ChartLieHom_slFinTwoBasis_zero]
      rw [h0', mul_apply_eq_comp, sl2ChartEnvelopingHom_sl2EvalH, map_smul, sl2ChartE_pow_X_pow,
        smul_smul]
  have hQ0 : Q = 0 := by
    ext b₀ : 1
    have hroot : ∀ m : ℕ, (Q b₀).eval (lam - 2 * ((b₀ + m : ℕ) : K)) = 0 := fun m ↦ by
      have hm := congrArg (fun q : K[X] ↦ q.coeff m) (happ (b₀ + m))
      rw [coeff_add, finsetSum_coeff, finsetSum_coeff, coeff_zero] at hm
      have hP0' : ∑ a ∈ P.support, (((P a).eval (lam - 2 * ((b₀ + m : ℕ) : K)) *
          ∏ j ∈ Finset.range (a + 1), ((((b₀ + m + j : ℕ) : K)) - lam)) •
          (Polynomial.X ^ (b₀ + m + (a + 1)) : K[X])).coeff m = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [coeff_X_pow, show m ≠ b₀ + m + (a + 1) by omega]
      rw [hP0', zero_add] at hm
      have hQt : ∀ b : ℕ, b ≠ b₀ → (((Q b).eval (lam - 2 * ((b₀ + m : ℕ) : K)) *
          ∏ j ∈ Finset.range b, -((b₀ + m - j : ℕ) : K)) •
          (Polynomial.X ^ (b₀ + m - b) : K[X])).coeff m = 0 := fun b hbb₀ ↦ by
        by_cases hle : b ≤ b₀ + m
        · simp [coeff_X_pow, show m ≠ b₀ + m - b by omega]
        · have hprod0 : (∏ j ∈ Finset.range b, -((b₀ + m - j : ℕ) : K)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr (by omega) : b₀ + m ∈ Finset.range b)
              (by simp)
          rw [hprod0, mul_zero, zero_smul, coeff_zero]
      have hQs : ∑ b ∈ Q.support, (((Q b).eval (lam - 2 * ((b₀ + m : ℕ) : K)) *
          ∏ j ∈ Finset.range b, -((b₀ + m - j : ℕ) : K)) •
          (Polynomial.X ^ (b₀ + m - b) : K[X])).coeff m =
          (Q b₀).eval (lam - 2 * ((b₀ + m : ℕ) : K)) *
            ∏ j ∈ Finset.range b₀, -((b₀ + m - j : ℕ) : K) := by
        by_cases hb₀ : b₀ ∈ Q.support
        · rw [Finset.sum_eq_single b₀ (fun b _ ↦ hQt b) (fun h ↦ absurd hb₀ h)]; simp
        · rw [Finsupp.notMem_support_iff.mp hb₀, eval_zero, zero_mul]
          exact Finset.sum_eq_zero fun b hb ↦ hQt b (fun h ↦ hb₀ (h ▸ hb))
      rw [hQs] at hm
      exact (mul_eq_zero.mp hm).resolve_right <| Finset.prod_ne_zero_iff.mpr fun j hj ↦
        neg_ne_zero.mpr <| Nat.cast_ne_zero.mpr (by rw [Finset.mem_range] at hj; omega)
    refine (Q b₀).eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ ↦ lam - 2 * ((b₀ + m : ℕ) : K)) (fun m₁ m₂ heq ↦ ?_) hroot)
    dsimp only at heq
    exact Nat.add_left_cancel <| Nat.cast_injective <|
      mul_left_cancel₀ (two_ne_zero (α := K)) (by linear_combination -heq)
  have hP0 : P = 0 := by
    ext a₀ : 1
    let R_poly : K[X] := (P a₀).comp (C lam - C 2 * Polynomial.X) *
      ∏ j ∈ Finset.range (a₀ + 1), (Polynomial.X + C ((j : K) - lam))
    have hR_eval : ∀ k : ℕ, R_poly.eval (k : K) = 0 := fun k ↦ by
      have hk := congrArg (fun q : K[X] ↦ q.coeff (k + (a₀ + 1))) (happ k)
      rw [hQ0, Finsupp.support_zero, Finset.sum_empty, add_zero, finsetSum_coeff, coeff_zero] at hk
      have hPs : ∑ a ∈ P.support, (((P a).eval (lam - 2 * (k : K)) *
          ∏ j ∈ Finset.range (a + 1), (((k + j : ℕ) : K) - lam)) •
          (Polynomial.X ^ (k + (a + 1)) : K[X])).coeff (k + (a₀ + 1)) =
          (P a₀).eval (lam - 2 * (k : K)) *
            ∏ j ∈ Finset.range (a₀ + 1), (((k + j : ℕ) : K) - lam) := by
        by_cases ha₀ : a₀ ∈ P.support
        · rw [Finset.sum_eq_single a₀ (fun a _ haa₀ ↦ by simp [coeff_X_pow, haa₀.symm])
            (fun h ↦ absurd ha₀ h)]; simp
        · rw [Finsupp.notMem_support_iff.mp ha₀, eval_zero, zero_mul]
          exact Finset.sum_eq_zero fun a ha ↦ by
            simp [coeff_X_pow, show a₀ ≠ a from fun h ↦ ha₀ (h ▸ ha)]
      rw [hPs] at hk; simpa [R_poly, eval_mul, eval_comp, eval_prod, add_sub_assoc] using hk
    have hR0 : R_poly = 0 := R_poly.eq_zero_of_infinite_isRoot
      (Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → K)) Nat.cast_injective hR_eval)
    have hcomp0 : (P a₀).comp (C lam - C 2 * Polynomial.X) = 0 :=
      (mul_eq_zero.mp hR0).resolve_right
        (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _).ne_zero
    have hinv : (C lam - C 2 * Polynomial.X).comp
        (C ((2 : K)⁻¹ * lam) - C (2 : K)⁻¹ * Polynomial.X) = Polynomial.X := by
      have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
      rw [sub_comp, mul_comp, C_comp, C_comp, X_comp, mul_sub, ← mul_assoc,
        show (C 2 : K[X]) = C (2 : K) from map_ofNat C 2, ← C_mul, ← C_mul,
        show (2 : K) * ((2 : K)⁻¹ * lam) = lam by rw [← mul_assoc, h2, one_mul], h2, C_1, one_mul,
        sub_sub_cancel]
    calc P a₀ = (P a₀).comp Polynomial.X := comp_X.symm
      _ = ((P a₀).comp (C lam - C 2 * Polynomial.X)).comp _ := by rw [comp_assoc, hinv]
      _ = 0 := by rw [hcomp0, zero_comp]
  exact ⟨hP0, hQ0⟩

/-- Over any characteristic-zero field `K`,
`PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom lam u = 0` iff
`u = w * (Ω - λ(λ + 2))` for some `w : U(𝔰𝔩₂(K))`. -/
theorem sl2ChartEnvelopingHom_eq_zero_iff_exists_mul (lam : K)
    (u : UniversalEnvelopingAlgebra K (sl (Fin 2) K)) :
    sl2ChartEnvelopingHom lam u = 0 ↔
      ∃ w : UniversalEnvelopingAlgebra K (sl (Fin 2) K),
        u = w * (TauCeti.slTwoOmega K - algebraMap K _ (lam * (lam + 2))) := by
  refine ⟨fun hu ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨P, Q, w, rfl⟩ := exists_sl2ReducedForm_mod_omega lam u
    rw [map_add, map_mul, map_sub, sl2ChartEnvelopingHom_slTwoOmega, AlgHom.commutes,
      _root_.Algebra.algebraMap_eq_smul_one, sub_self, mul_zero, add_zero] at hu
    obtain ⟨rfl, rfl⟩ := sl2ReducedForm_eq_zero_of_map_eq_zero hu
    exact ⟨w, by simp [sl2ReducedForm]⟩
  · rw [hw, map_mul, map_sub, sl2ChartEnvelopingHom_slTwoOmega, AlgHom.commutes,
      _root_.Algebra.algebraMap_eq_smul_one, sub_self, mul_zero]

/-- `T : Module.End K K[X]` commutes with `PaperLib.LieAlgebra.SpecialLinear.sl2ChartE` and
`PaperLib.LieAlgebra.SpecialLinear.sl2ChartH lam` iff `T` is scalar. -/
theorem commutant_sl2ChartE_sl2ChartH (lam : K) (T : Module.End K K[X]) :
    Commute T sl2ChartE ∧ Commute T (sl2ChartH lam) ↔
      T ∈ Set.range (algebraMap K (Module.End K K[X])) := by
  refine ⟨fun ⟨hE, hH⟩ ↦ ⟨(T 1).coeff 0, ?_⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ ⟨_root_.Algebra.commutes c _, _root_.Algebra.commutes c _⟩⟩
  symm; refine polynomial_end_ext_X_pow fun k ↦ ?_
  rw [_root_.Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  have heig : ∀ n : ℕ, T (Polynomial.X ^ n) = (T (Polynomial.X ^ n)).coeff n • Polynomial.X ^ n :=
    fun n ↦ by
      have hn := LinearMap.congr_fun hH.eq (Polynomial.X ^ n)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, sl2ChartH_X_pow, map_smul] at hn
      ext m; rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul]; split_ifs with hnm
      · subst hnm; ring
      · rw [mul_zero]; have hm := congrArg (fun q : K[X] ↦ q.coeff m) hn
        rw [AddMonoidAlgebra.coeff_smul_apply, coeff_sl2ChartH, smul_eq_mul] at hm
        have hdiff : (lam - 2 * (n : K)) - (lam - 2 * (m : K)) ≠ 0 := by
          rw [show (lam - 2 * (n : K)) - (lam - 2 * (m : K)) = 2 * ((m : K) - (n : K)) by ring]
          exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hnm))
        exact (mul_eq_zero.mp (show ((lam - 2 * (n : K)) - (lam - 2 * (m : K))) *
          (T (Polynomial.X ^ n)).coeff m = 0 by linear_combination hm)).resolve_left hdiff
  have hcoeff : ∀ n : ℕ, (T (Polynomial.X ^ n)).coeff n = (T 1).coeff 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := LinearMap.congr_fun hE.eq (Polynomial.X ^ (n + 1))
      rw [mul_apply_eq_comp, mul_apply_eq_comp, heig (n + 1), map_smul, sl2ChartE_X_pow,
        Nat.add_sub_cancel, map_smul, heig n] at hn
      have hc := congrArg (fun q : K[X] ↦ q.coeff n) hn
      simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, ite_true, smul_eq_mul,
        mul_one] at hc
      exact (mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
        (by linear_combination -hc)).trans ih
  rw [heig k, hcoeff k]

end FaithfulnessGeneral

section FaithfulnessGlobalSections

variable {K : Type} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, `Z_K(U(𝔰𝔩₂(K)))` is generated over `K` by `Ω`. -/
theorem adjoin_slTwoOmegaCenter_eq_top :
    _root_.Algebra.adjoin K ({TauCeti.slTwoOmegaCenter K} :
      Set (Subalgebra.center K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)))) = ⊤ := by
  rw [_root_.Algebra.adjoin_singleton_eq_range_aeval, _root_.eq_top_iff]
  exact fun z _ ↦ TauCeti.aeval_slTwoOmegaCenter_bijective.2 z

/-- Principal-ideal presentation of `PaperLib.Algebra.centralKernelIdeal` at
`TauCeti.slTwoWeight lam`. -/
theorem mem_centralKernelIdeal_slTwoWeight_iff (lam : K)
    {u : UniversalEnvelopingAlgebra K (sl (Fin 2) K)} :
    u ∈ PaperLib.Algebra.centralKernelIdeal
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam)) ↔
      ∃ w : UniversalEnvelopingAlgebra K (sl (Fin 2) K),
        u = w * (TauCeti.slTwoOmega K - algebraMap K _ (lam * (lam + 2))) := by
  rw [PaperLib.Algebra.mem_centralKernelIdeal_iff_exists_mul _ adjoin_slTwoOmegaCenter_eq_top,
    TauCeti.coe_slTwoOmegaCenter, vermaCentralCharacter_slTwoWeight_slTwoOmegaCenter]

/-- **Rank-one Beilinson–Bernstein faithfulness**:
`PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom lam u = 0` iff
`u ∈ PaperLib.Algebra.centralKernelIdeal χ_lam`. -/
theorem sl2ChartEnvelopingHom_eq_zero_iff_mem_centralKernelIdeal (lam : K)
    (u : UniversalEnvelopingAlgebra K (sl (Fin 2) K)) :
    sl2ChartEnvelopingHom lam u = 0 ↔
      u ∈ PaperLib.Algebra.centralKernelIdeal
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam)) :=
  (sl2ChartEnvelopingHom_eq_zero_iff_exists_mul lam u).trans
    (mem_centralKernelIdeal_slTwoWeight_iff lam).symm

/-- Every `z ∈ Z_K(U(𝔰𝔩₂(K)))` acts under
`PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom lam` via `χ_lam`. -/
theorem sl2ChartEnvelopingHom_coe_center (lam : K)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K (sl (Fin 2) K))) :
    sl2ChartEnvelopingHom lam (z : _) =
      algebraMap K (Module.End K K[X])
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam) z) := by
  have hhom : (sl2ChartEnvelopingHom lam).comp (Subalgebra.center K _).val =
      (_root_.Algebra.ofId K (Module.End K K[X])).comp
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam)) := by
    apply AlgHom.ext_of_adjoin_eq_top adjoin_slTwoOmegaCenter_eq_top; rintro _ rfl
    rw [AlgHom.comp_apply, Subalgebra.coe_val, TauCeti.coe_slTwoOmegaCenter,
      sl2ChartEnvelopingHom_slTwoOmega, AlgHom.comp_apply,
      vermaCentralCharacter_slTwoWeight_slTwoOmegaCenter, _root_.Algebra.ofId_apply,
      _root_.Algebra.algebraMap_eq_smul_one]
  exact AlgHom.congr_fun hhom z

/-- Rank-one Beilinson–Bernstein global-section `K`-algebra homomorphism
`Φ_λ : U_{χ_λ}(𝔰𝔩₂(K)) →ₐ[K] Module.End K K[X]`. -/
noncomputable def sl2BBGlobalSectionHom (lam : K) :
    PaperLib.Algebra.CentralReduction
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam)) →ₐ[K]
      Module.End K K[X] :=
  PaperLib.Algebra.centralReductionLift
    (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam))
    (sl2ChartEnvelopingHom lam) (sl2ChartEnvelopingHom_coe_center lam)

/-- `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom lam` evaluates on
`PaperLib.Algebra.centralReductionMk` as
`PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom lam`. -/
@[simp, grind =]
theorem sl2BBGlobalSectionHom_mk (lam : K)
    (u : UniversalEnvelopingAlgebra K (sl (Fin 2) K)) :
    sl2BBGlobalSectionHom lam
      (PaperLib.Algebra.centralReductionMk
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam)) u) =
      sl2ChartEnvelopingHom lam u := by
  exact PaperLib.Algebra.centralReductionLift_mk _ _ _ u

/-- `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom lam` evaluates on
`PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction` as
`PaperLib.LieAlgebra.SpecialLinear.sl2ChartLieHom lam`. -/
@[simp, grind =]
theorem sl2BBGlobalSectionHom_ιCentralReduction (lam : K) (x : sl (Fin 2) K) :
    sl2BBGlobalSectionHom lam
      (PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam)) x) =
      sl2ChartLieHom lam x := by
  rw [PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction_apply, sl2BBGlobalSectionHom_mk,
    sl2ChartEnvelopingHom_ι]

/-- **Injectivity of the Beilinson–Bernstein global-section map**
`PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom`. -/
theorem sl2BBGlobalSectionHom_injective (lam : K) :
    Function.Injective (sl2BBGlobalSectionHom lam) := by
  refine (injective_iff_map_eq_zero (sl2BBGlobalSectionHom lam)).mpr fun c hc ↦ ?_
  obtain ⟨u, rfl⟩ := PaperLib.Algebra.centralReductionMk_surjective _ c
  rw [sl2BBGlobalSectionHom_mk, sl2ChartEnvelopingHom_eq_zero_iff_mem_centralKernelIdeal] at hc
  exact PaperLib.Algebra.centralReductionMk_eq_zero_iff.mpr hc

/-- Codomain restriction of `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom lam` into
`PaperLib.Polynomial.weylAlgebra K`. -/
noncomputable def sl2BBGlobalSectionWeylHom (lam : K) :
    PaperLib.Algebra.CentralReduction
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam)) →ₐ[K]
      PaperLib.Polynomial.weylAlgebra K :=
  (sl2BBGlobalSectionHom lam).codRestrict (PaperLib.Polynomial.weylAlgebra K) fun c ↦ by
    obtain ⟨u, rfl⟩ := PaperLib.Algebra.centralReductionMk_surjective _ c
    rw [sl2BBGlobalSectionHom_mk]; exact range_sl2ChartEnvelopingHom_le_weylAlgebra lam ⟨u, rfl⟩

/-- Coercion of `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionWeylHom lam c` to
`Module.End K K[X]` agrees with `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionHom lam c`. -/
@[simp, grind =]
theorem coe_sl2BBGlobalSectionWeylHom_apply (lam : K)
    (c : PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight lam))) :
    (sl2BBGlobalSectionWeylHom lam c : Module.End K K[X]) = sl2BBGlobalSectionHom lam c := by
  rfl

/-- `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionWeylHom lam` is injective. -/
theorem sl2BBGlobalSectionWeylHom_injective (lam : K) :
    Function.Injective (sl2BBGlobalSectionWeylHom lam) := fun _ _ h ↦
  sl2BBGlobalSectionHom_injective lam (congrArg Subtype.val h)

/-- Rank-one Beilinson–Bernstein global-section embedding into
`MvPolynomial.weylAlgebra K Unit`. -/
noncomputable def sl2BBGlobalSectionMvWeylHom (lam : K) :
    PaperLib.Algebra.CentralReduction
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight lam)) →ₐ[K]
      MvPolynomial.weylAlgebra K Unit :=
  (PaperLib.Polynomial.weylAlgebraEquivMvPolynomial K).toAlgHom.comp
    (sl2BBGlobalSectionWeylHom lam)

/-- Evaluation formula for `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionMvWeylHom lam` via
`PaperLib.Polynomial.weylAlgebraEquivMvPolynomial K`. -/
@[simp, grind =]
theorem sl2BBGlobalSectionMvWeylHom_apply (lam : K)
    (c : PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight lam))) :
    sl2BBGlobalSectionMvWeylHom lam c =
      PaperLib.Polynomial.weylAlgebraEquivMvPolynomial K (sl2BBGlobalSectionWeylHom lam c) := by
  rfl

/-- `PaperLib.LieAlgebra.SpecialLinear.sl2BBGlobalSectionMvWeylHom lam` is injective. -/
theorem sl2BBGlobalSectionMvWeylHom_injective (lam : K) :
    Function.Injective (sl2BBGlobalSectionMvWeylHom lam) :=
  (PaperLib.Polynomial.weylAlgebraEquivMvPolynomial K).injective.comp
    (sl2BBGlobalSectionWeylHom_injective lam)

/-- The central reduction `U_{χ_λ}(𝔰𝔩₂(K))` has no zero divisors. -/
instance instNoZeroDivisorsCentralReductionSl2 (lam : K) :
    NoZeroDivisors (PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight lam))) :=
  Function.Injective.noZeroDivisors (sl2BBGlobalSectionWeylHom lam)
    (sl2BBGlobalSectionWeylHom_injective lam) (map_zero _) (map_mul _)

/-- The central reduction `U_{χ_λ}(𝔰𝔩₂(K))` is a domain. -/
instance instIsDomainCentralReductionSl2 (lam : K) :
    IsDomain (PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight lam))) := by
  have : Nontrivial (PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight lam))) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := Module.End K K[X])
      (by simpa using congrArg (sl2BBGlobalSectionHom lam) h)⟩⟩
  exact NoZeroDivisors.to_isDomain _

/-- The central reduction `U_{χ_λ}(𝔰𝔩₂(K))` is noncommutative (`∃ a b, a * b ≠ b * a`). -/
theorem exists_mul_ne_mul_centralReduction_sl2 (lam : K) :
    ∃ a b : PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight lam)),
      a * b ≠ b * a := by
  let χ := TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)
  refine ⟨PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction χ (TauCeti.slFinTwoBasis K 2),
    PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction χ (TauCeti.slFinTwoBasis K 0),
    fun hcomm ↦ ?_⟩
  have hmap := congrArg (sl2BBGlobalSectionHom lam) (sub_eq_zero.mpr hcomm)
  rw [map_sub, map_mul, map_mul, sl2BBGlobalSectionHom_ιCentralReduction,
    sl2BBGlobalSectionHom_ιCentralReduction, sl2ChartLieHom_slFinTwoBasis_two,
    sl2ChartLieHom_slFinTwoBasis_zero, ← LieRing.of_associative_ring_bracket,
    lie_sl2ChartH_sl2ChartE, map_zero] at hmap
  have heval := congrArg (fun q : K[X] ↦ q.coeff 0) (LinearMap.congr_fun hmap Polynomial.X)
  simp only [LinearMap.smul_apply, sl2ChartE_X, smul_neg, LinearMap.zero_apply, coeff_neg,
    AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_one_zero, smul_eq_mul, mul_one,
    coeff_zero] at heval
  exact neg_ne_zero.mpr two_ne_zero heval

/-- The center of `U_{χ_λ}(𝔰𝔩₂(K))` is the scalar subalgebra `⊥`. -/
theorem center_centralReduction_sl2_eq_bot (lam : K) :
    Subalgebra.center K (PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight lam))) = ⊥ := by
  let χ := TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)
  refine le_antisymm (fun z hz ↦ ?_) bot_le; rw [Subalgebra.mem_center_iff] at hz
  have hE : Commute (sl2BBGlobalSectionHom lam z) sl2ChartE := by
    have h0 := congrArg (sl2BBGlobalSectionHom lam)
      (hz (PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction χ (TauCeti.slFinTwoBasis K 0)))
    rwa [map_mul, map_mul, sl2BBGlobalSectionHom_ιCentralReduction,
      sl2ChartLieHom_slFinTwoBasis_zero, eq_comm] at h0
  have hH : Commute (sl2BBGlobalSectionHom lam z) (sl2ChartH lam) := by
    have h2 := congrArg (sl2BBGlobalSectionHom lam)
      (hz (PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction χ (TauCeti.slFinTwoBasis K 2)))
    rwa [map_mul, map_mul, sl2BBGlobalSectionHom_ιCentralReduction,
      sl2ChartLieHom_slFinTwoBasis_two, eq_comm] at h2
  obtain ⟨c, hc⟩ := (commutant_sl2ChartE_sl2ChartH lam _).mp ⟨hE, hH⟩
  exact _root_.Algebra.mem_bot.mpr
    ⟨c, sl2BBGlobalSectionHom_injective lam ((AlgHom.commutes _ c).trans hc)⟩

end FaithfulnessGlobalSections

end PaperLib.LieAlgebra.SpecialLinear
