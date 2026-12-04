module

public import PaperLib.Algebra.MvPolynomial.RealStability.Polarization
public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis

/-!
# Weyl Polynomial Differential Operators and Sufficiency of the Symbol Criterion

This module defines finite-order polynomial differential operators on `MvPolynomial σ R` in normal
form `T = ∑_{(α, β)} c(α, β) z^α ∂^β` together with their algebraic symbol `F_T(z, w)` and
reflected symbol `F_T(z, -w)` in `MvPolynomial (σ ⊕ σ) R`, and proves the sufficiency direction
of the Borcea–Brändén symbol characterization of linear real-stability preservers under standard
Lean axioms.

## Main definitions

* `PaperLib.MvPolynomial.weylSeriesOp`: normal-ordered finite-order polynomial differential
  operator `∑_{(α, β)} c(α, β) z^α ∂^β`.
* `PaperLib.MvPolynomial.weylSymbol`: algebraic symbol `F_T(z, w) = ∑_{(α, β)} c(α, β) z^α w^β`.
* `PaperLib.MvPolynomial.weylReflectedSymbol`: reflected symbol `F_T(z, -w)`.

## Main results

* `PaperLib.MvPolynomial.aeval_weylSymbol`, `PaperLib.MvPolynomial.aeval_weylReflectedSymbol`.
* `PaperLib.MvPolynomial.IsRealStable.weylSeriesOp_of_weylReflectedSymbol`: if
  `weylReflectedSymbol c` is real-stable, then `weylSeriesOp c` preserves real stability on
  `MvPolynomial σ ℝ`.

## References

* Julius Borcea and Petter Brändén, *The Lee–Yang and Pólya–Schur programs. I. Linear operators
  preserving stability*, Inventiones Mathematicae 177 (2009), no. 3, 541–569,
  DOI `10.1007/s00222-009-0189-3`.
* David G. Wagner, *Multivariate stable polynomials: theory and applications*, Bulletin of the
  American Mathematical Society 48 (2010), no. 1, 53–84, DOI `10.1090/s0273-0979-2010-01321-5`.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Interleaved Polarization–Contraction Reduction for One Momentum Variable -/

section OneCoordReduction

private lemma degreeOf_neg_eq {α : Type*} (i : α) (p : _root_.MvPolynomial α ℝ) :
    (-p).degreeOf i = p.degreeOf i := by
  classical
  apply le_antisymm
  · refine _root_.MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hm' : m ∈ p.support := by simpa [_root_.MvPolynomial.mem_support_iff] using hm
    exact _root_.MvPolynomial.monomial_le_degreeOf i hm'
  · refine _root_.MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hm' : m ∈ (-p).support := by simpa [_root_.MvPolynomial.mem_support_iff] using hm
    exact _root_.MvPolynomial.monomial_le_degreeOf i hm'

private lemma degreeOf_sub_le_max {α : Type*} (i : α) (p q : _root_.MvPolynomial α ℝ) :
    (p - q).degreeOf i ≤ max (p.degreeOf i) (q.degreeOf i) := by
  rw [sub_eq_add_neg, ← degreeOf_neg_eq i q]
  exact _root_.MvPolynomial.degreeOf_add_le i p (-q)

private lemma degreeOf_smul_le {α : Type*} (i : α) (c : ℝ) (p : _root_.MvPolynomial α ℝ) :
    (c • p).degreeOf i ≤ p.degreeOf i := by
  classical
  refine _root_.MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [_root_.MvPolynomial.mem_support_iff, _root_.MvPolynomial.coeff_smul, smul_eq_mul] at hm
  exact _root_.MvPolynomial.monomial_le_degreeOf i
    (_root_.MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))

private lemma degreeOf_X_le_one {α : Type*} (i j : α) :
    (X j : _root_.MvPolynomial α ℝ).degreeOf i ≤ 1 := by
  classical
  refine _root_.MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [X, _root_.MvPolynomial.mem_support_iff, coeff_monomial] at hm
  split_ifs at hm with h
  · subst h; rw [Finsupp.single_apply]; split_ifs <;> omega
  · exact (hm rfl).elim

private lemma degreeOf_rename_eq_zero_of_forall_ne {α β : Type*} (f : α → β) (b : β)
    (hf : ∀ a, f a ≠ b) (P : _root_.MvPolynomial α ℝ) :
    (_root_.MvPolynomial.rename f P).degreeOf b = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (_root_.MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_)
  rw [P.as_sum, map_sum] at hm
  rcases Finset.mem_biUnion.mp (_root_.MvPolynomial.support_sum hm) with ⟨s, _, hms⟩
  rw [_root_.MvPolynomial.rename_monomial, _root_.MvPolynomial.mem_support_iff,
    coeff_monomial] at hms
  split_ifs at hms with hmeq
  · subst hmeq
    have hsum_b : ∀ T : Finset α,
        (∑ x ∈ T, Finsupp.single (f x) (s x)) b = 0 := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => rfl
      | insert x T hxT ih =>
        rw [Finset.sum_insert hxT, Finsupp.add_apply, ih, add_zero, Finsupp.single_apply]
        split_ifs with hfx
        · exact absurd hfx (hf x)
        · rfl
    rw [Finsupp.mapDomain, Finsupp.sum, hsum_b]
  · exact (hms rfl).elim

private lemma pderiv_rename_eq_zero_of_forall_ne {α β : Type*} (f : α → β) (b : β)
    (hf : ∀ a, f a ≠ b) (P : _root_.MvPolynomial α ℝ) :
    _root_.MvPolynomial.pderiv b (_root_.MvPolynomial.rename f P) = 0 := by
  induction P using _root_.MvPolynomial.induction_on with
  | C _ => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p a hp =>
    rw [map_mul, _root_.MvPolynomial.pderiv_mul, hp, zero_mul, zero_add, rename_X,
      _root_.MvPolynomial.pderiv_X_of_ne (hf a), mul_zero]

private lemma pderiv_rename_of_injOn {α β : Type*} (f : α → β) (a₀ : α)
    (hf : ∀ a, f a = f a₀ → a = a₀) (P : _root_.MvPolynomial α ℝ) :
    _root_.MvPolynomial.pderiv (f a₀) (_root_.MvPolynomial.rename f P) =
      _root_.MvPolynomial.rename f (_root_.MvPolynomial.pderiv a₀ P) := by
  induction P using _root_.MvPolynomial.induction_on with
  | C _ => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p a hp =>
    calc _root_.MvPolynomial.pderiv (f a₀) (_root_.MvPolynomial.rename f (p * X a))
        = _root_.MvPolynomial.pderiv (f a₀) (_root_.MvPolynomial.rename f p * X (f a)) := by
            rw [map_mul, rename_X]
      _ = _root_.MvPolynomial.pderiv (f a₀) (_root_.MvPolynomial.rename f p) * X (f a) +
            _root_.MvPolynomial.rename f p * _root_.MvPolynomial.pderiv (f a₀) (X (f a)) :=
            _root_.MvPolynomial.pderiv_mul
      _ = _root_.MvPolynomial.rename f (_root_.MvPolynomial.pderiv a₀ (p * X a)) := by
            rw [hp, _root_.MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, rename_X]
            congr 2
            by_cases ha : a = a₀
            · subst ha
              rw [_root_.MvPolynomial.pderiv_X_self, _root_.MvPolynomial.pderiv_X_self, map_one]
            · have hfa : f a ≠ f a₀ := fun h ↦ ha (hf a h)
              rw [_root_.MvPolynomial.pderiv_X_of_ne hfa, _root_.MvPolynomial.pderiv_X_of_ne ha,
                map_zero]

private noncomputable def walshLiebSokalStep {τ : Type*} (d : ℕ) :
    _root_.MvPolynomial (τ ⊕ Fin 2) ℝ →ₗ[ℝ] _root_.MvPolynomial (τ ⊕ Fin 2) ℝ where
  toFun G := G - C (1 / (d : ℝ)) *
    (X (Sum.inr 1) * _root_.MvPolynomial.pderiv (Sum.inr 1) G +
      _root_.MvPolynomial.pderiv (Sum.inr 0) (_root_.MvPolynomial.pderiv (Sum.inr 1) G))
  map_add' G₁ G₂ := by simp only [map_add]; ring
  map_smul' c G := by
    simp only [RingHom.id_apply, Algebra.smul_def, algebraMap_eq, _root_.MvPolynomial.pderiv_C_mul]
    ring

private lemma isRealStable_walshLiebSokalStep {τ : Type*} [Finite τ] {d : ℕ} (hd : 1 ≤ d)
    {G : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ} (hG : G.IsRealStable)
    (hdeg : G.degreeOf (Sum.inr 1) ≤ d) :
    (walshLiebSokalStep d G).IsRealStable := by
  classical
  cases nonempty_fintype τ
  let e₁ : τ ⊕ Fin 2 ≃ (τ ⊕ Unit) ⊕ Unit :=
    { toFun := Sum.elim (Sum.inl ∘ Sum.inl)
        (fun i ↦ if i = 0 then Sum.inl (Sum.inr ()) else Sum.inr ())
      invFun := Sum.elim (Sum.elim Sum.inl (fun _ ↦ Sum.inr 0)) (fun _ ↦ Sum.inr 1)
      left_inv := fun k ↦ by
        rcases k with t | i
        · rfl
        · fin_cases i <;> rfl
      right_inv := fun k ↦ by
        rcases k with (t | ⟨⟩) | ⟨⟩ <;> rfl }
  have hdeg₁ : (_root_.MvPolynomial.rename e₁ G).degreeOf (Sum.inr ()) ≤ d := by
    conv_lhs => rw [G.as_sum, map_sum]
    rw [_root_.MvPolynomial.degreeOf_le_iff]
    intro m hm
    rcases Finset.mem_biUnion.mp (_root_.MvPolynomial.support_sum hm) with ⟨s, hs, hms⟩
    rw [_root_.MvPolynomial.rename_monomial, _root_.MvPolynomial.mem_support_iff,
      coeff_monomial] at hms
    split_ifs at hms with hmeq
    · subst hmeq
      have he1 : (Sum.inr () : (τ ⊕ Unit) ⊕ Unit) = e₁ (Sum.inr 1) := rfl
      rw [he1, Finsupp.mapDomain_apply_of_injective e₁.injective s (Sum.inr 1)]
      exact (_root_.MvPolynomial.monomial_le_degreeOf (Sum.inr 1) hs).trans hdeg
    · exact (hms rfl).elim
  have hpol := IsRealStable.walshPolarizeStep hd (IsRealStable.rename e₁ hG) hdeg₁
  let e₂ : (τ ⊕ Unit) ⊕ Fin 2 ≃ (τ ⊕ Unit) ⊕ Fin 2 :=
    { toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr 0))
        (fun i ↦ if i = 0 then Sum.inl (Sum.inr ()) else Sum.inr 1)
      invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr 0))
        (fun i ↦ if i = 0 then Sum.inl (Sum.inr ()) else Sum.inr 1)
      left_inv := fun k ↦ by
        rcases k with (t | ⟨⟩) | i
        · rfl
        · rfl
        · fin_cases i <;> rfl
      right_inv := fun k ↦ by
        rcases k with (t | ⟨⟩) | i
        · rfl
        · rfl
        · fin_cases i <;> rfl }
  let P₁ := _root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2)))
      (_root_.MvPolynomial.rename e₁ G) +
    C (1 / (d : ℝ)) * (X (Sum.inr 1) - X (Sum.inr 0)) *
      _root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2)))
        (_root_.MvPolynomial.pderiv (Sum.inr ()) (_root_.MvPolynomial.rename e₁ G))
  let P₂ := _root_.MvPolynomial.rename e₂ P₁
  have hP₂_rs : P₂.IsRealStable := IsRealStable.rename e₂ hpol
  let embW : τ ⊕ Fin 2 → (τ ⊕ Unit) ⊕ Fin 2 :=
    Sum.elim (Sum.inl ∘ Sum.inl) (fun i ↦ if i = 0 then Sum.inr 0 else Sum.inl (Sum.inr ()))
  have hcomp_emb : e₂ ∘ Sum.map id (fun _ : Unit ↦ (0 : Fin 2)) ∘ e₁ = embW := by
    ext k
    rcases k with t | i
    · rfl
    · fin_cases i <;> rfl
  have hP₂_eq : P₂ = _root_.MvPolynomial.rename embW G +
      C (1 / (d : ℝ)) * (X (Sum.inr 1) - X (Sum.inl (Sum.inr ()))) *
        _root_.MvPolynomial.rename embW (_root_.MvPolynomial.pderiv (Sum.inr 1) G) := by
    dsimp only [P₂, P₁]
    have hpd_e1 : _root_.MvPolynomial.pderiv (Sum.inr ()) (_root_.MvPolynomial.rename e₁ G) =
        _root_.MvPolynomial.rename e₁ (_root_.MvPolynomial.pderiv (Sum.inr 1) G) := by
      have := (rename_pderiv_equiv e₁ (Sum.inr 1) G).symm
      simpa [e₁] using this
    rw [hpd_e1]
    simp only [map_add, map_mul, map_sub, rename_C, rename_X, rename_rename, hcomp_emb]
    rfl
  have hembW_ne : ∀ k : τ ⊕ Fin 2, embW k ≠ Sum.inr 1 := fun k ↦ by
    rcases k with t | i
    · nofun
    · fin_cases i <;> simp [embW]
  have hdeg_embW : ∀ H : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ,
      (_root_.MvPolynomial.rename embW H).degreeOf (Sum.inr 1) = 0 :=
    degreeOf_rename_eq_zero_of_forall_ne embW (Sum.inr 1) hembW_ne
  have hdeg_P₂ : P₂.degreeOf (Sum.inr 1) ≤ 1 := by
    rw [hP₂_eq]
    refine (_root_.MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [hdeg_embW]; exact Nat.zero_le 1
    · refine (_root_.MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rw [hdeg_embW, add_zero]
      refine (_root_.MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rw [_root_.MvPolynomial.degreeOf_C, zero_add]
      exact (degreeOf_sub_le_max _ _ _).trans
        (max_le (degreeOf_X_le_one _ _) (degreeOf_X_le_one _ _))
  have hLS := IsRealStable.liebSokalStep hP₂_rs hdeg_P₂
  let proj : (τ ⊕ Unit) ⊕ Fin 2 → τ ⊕ Fin 2 :=
    Sum.elim (Sum.elim Sum.inl (fun _ ↦ Sum.inr 1))
      (fun i ↦ if i = 0 then Sum.inr 0 else Sum.inr 1)
  have hproj_rs := IsRealStable.rename proj hLS
  have hpderiv_embW_inr1 : ∀ H : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ,
      _root_.MvPolynomial.pderiv (Sum.inr 1) (_root_.MvPolynomial.rename embW H) = 0 :=
    pderiv_rename_eq_zero_of_forall_ne embW (Sum.inr 1) hembW_ne
  have hpderiv_embW_inr0 : ∀ H : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ,
      _root_.MvPolynomial.pderiv (Sum.inr 0) (_root_.MvPolynomial.rename embW H) =
        _root_.MvPolynomial.rename embW (_root_.MvPolynomial.pderiv (Sum.inr 0) H) := by
    intro H
    simpa [embW] using pderiv_rename_of_injOn embW (Sum.inr 0) (fun k hk ↦ by
      rcases k with t | i
      · simp [embW] at hk
      · fin_cases i
        · rfl
        · simp [embW] at hk) H
  have hpderiv_w' : _root_.MvPolynomial.pderiv (Sum.inr 1) P₂ =
      C (1 / (d : ℝ)) *
        _root_.MvPolynomial.rename embW (_root_.MvPolynomial.pderiv (Sum.inr 1) G) := by
    rw [hP₂_eq, map_add, hpderiv_embW_inr1 G, zero_add, _root_.MvPolynomial.pderiv_mul,
      hpderiv_embW_inr1, mul_zero, add_zero, _root_.MvPolynomial.pderiv_C_mul]
    have hsub_pd : _root_.MvPolynomial.pderiv (Sum.inr 1)
        ((X (Sum.inr 1) - X (Sum.inl (Sum.inr ()))) :
          _root_.MvPolynomial ((τ ⊕ Unit) ⊕ Fin 2) ℝ) = 1 := by
      rw [map_sub, _root_.MvPolynomial.pderiv_X_self,
        _root_.MvPolynomial.pderiv_X_of_ne Sum.inl_ne_inr, sub_zero]
    rw [hsub_pd, mul_one]
  have hpderiv_yw' :
      _root_.MvPolynomial.pderiv (Sum.inr 1) (_root_.MvPolynomial.pderiv (Sum.inr 0) P₂) =
        C (1 / (d : ℝ)) * _root_.MvPolynomial.rename embW
          (_root_.MvPolynomial.pderiv (Sum.inr 0) (_root_.MvPolynomial.pderiv (Sum.inr 1) G)) := by
    rw [_root_.MvPolynomial.pderiv_comm (Sum.inr 1) (Sum.inr 0) P₂, hpderiv_w',
      _root_.MvPolynomial.pderiv_C_mul, hpderiv_embW_inr0]
  let Φ :
      _root_.MvPolynomial ((τ ⊕ Unit) ⊕ Fin 2) ℝ →ₐ[ℝ] _root_.MvPolynomial (τ ⊕ Fin 2) ℝ :=
    (_root_.MvPolynomial.rename proj).comp
      (aeval (Function.update X (Sum.inr 1) (0 : _root_.MvPolynomial ((τ ⊕ Unit) ⊕ Fin 2) ℝ)))
  have hhom : ∀ H : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ,
      Φ (_root_.MvPolynomial.rename embW H) = H := fun H ↦ by
    have h : Φ.comp (_root_.MvPolynomial.rename embW) = AlgHom.id ℝ _ :=
      _root_.MvPolynomial.algHom_ext fun k ↦ by
        rcases k with t | i
        · simp [Φ, embW, proj]
        · fin_cases i <;> simp [Φ, embW, proj]
    exact AlgHom.congr_fun h H
  have hout_eq : Φ (P₂ - _root_.MvPolynomial.pderiv (Sum.inr 1)
        (_root_.MvPolynomial.pderiv (Sum.inr 0) P₂)) =
      walshLiebSokalStep d G := by
    rw [hpderiv_yw', hP₂_eq]
    simp only [map_sub, map_add, map_mul, hhom]
    have hΦC : Φ (C (1 / (d : ℝ))) = C (1 / (d : ℝ)) := by simp [Φ]
    have hΦ1 : Φ (X (Sum.inr 1)) = 0 := by simp [Φ]
    have hΦu : Φ (X (Sum.inl (Sum.inr ()))) = X (Sum.inr 1) := by
      simp [Φ, proj]
    rw [hΦC, hΦ1, hΦu, zero_sub]
    change _ = G - C (1 / (d : ℝ)) *
      (X (Sum.inr 1) * _root_.MvPolynomial.pderiv (Sum.inr 1) G +
        _root_.MvPolynomial.pderiv (Sum.inr 0) (_root_.MvPolynomial.pderiv (Sum.inr 1) G))
    ring
  change (Φ (P₂ - _root_.MvPolynomial.pderiv (Sum.inr 1)
    (_root_.MvPolynomial.pderiv (Sum.inr 0) P₂))).IsRealStable at hproj_rs
  rwa [← hout_eq]

private lemma degreeOf_walshLiebSokalStep_le {τ : Type*} {d : ℕ} (hd : 1 ≤ d)
    {G : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ} (hdeg : G.degreeOf (Sum.inr 1) ≤ d) :
    (walshLiebSokalStep d G).degreeOf (Sum.inr 1) ≤ d - 1 := by
  classical
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let iw : τ ⊕ Fin 2 := Sum.inr 1
  let iy : τ ⊕ Fin 2 := Sum.inr 0
  have hmon : ∀ s ∈ G.support,
      (walshLiebSokalStep d (monomial s (G.coeff s))).degreeOf iw ≤ d - 1 := by
    intro s hs
    have hsi : s iw ≤ d := (_root_.MvPolynomial.monomial_le_degreeOf iw hs).trans hdeg
    let a := G.coeff s
    have hXpd :
        (X iw : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ) * _root_.MvPolynomial.pderiv iw (monomial s a) =
          C (s iw : ℝ) * monomial s a := by
      by_cases hs0 : s iw = 0
      · simp [_root_.MvPolynomial.pderiv_monomial, hs0]
      · rw [_root_.MvPolynomial.pderiv_monomial, X, monomial_mul_monomial, one_mul, C_mul_monomial,
          mul_comm a]
        have hidx : Finsupp.single iw 1 + (s - Finsupp.single iw 1) = s := by
          ext k
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · omega
        rw [hidx]
    have hstep_mon : walshLiebSokalStep d (monomial s a) =
        C (1 - (s iw : ℝ) / (d : ℝ)) * monomial s a -
          C (1 / (d : ℝ)) *
            _root_.MvPolynomial.pderiv iy (_root_.MvPolynomial.pderiv iw (monomial s a)) := by
      change monomial s a - C (1 / (d : ℝ)) *
        (X iw * _root_.MvPolynomial.pderiv iw (monomial s a) +
          _root_.MvPolynomial.pderiv iy (_root_.MvPolynomial.pderiv iw (monomial s a))) = _
      rw [hXpd]
      have hC : (C (1 - (s iw : ℝ) / (d : ℝ)) : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ) =
          1 - C (1 / (d : ℝ)) * C (s iw : ℝ) := by
        rw [← C_mul, ← C_1, ← map_sub]; congr 1; ring
      rw [hC]; ring
    rw [hstep_mon]
    have hsecond : (C (1 / (d : ℝ)) * _root_.MvPolynomial.pderiv iy
        (_root_.MvPolynomial.pderiv iw (monomial s a))).degreeOf iw ≤ d - 1 := by
      rw [_root_.MvPolynomial.pderiv_monomial, _root_.MvPolynomial.pderiv_monomial, C_mul_monomial,
        _root_.MvPolynomial.degreeOf_le_iff]
      intro m hm
      rw [_root_.MvPolynomial.mem_support_iff, coeff_monomial] at hm
      split_ifs at hm with hmeq
      · subst hmeq
        have hyiw : (Finsupp.single iy 1 : τ ⊕ Fin 2 →₀ ℕ) iw = 0 := by
          rw [Finsupp.single_apply]; split_ifs with h
          · exact absurd h (fun h' ↦ Fin.zero_ne_one (Sum.inr.inj h'))
          · rfl
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hyiw]
        omega
      · exact (hm rfl).elim
    by_cases hsd : s iw = d
    · rw [hsd, div_self hd_ne, sub_self, C_0, zero_mul, zero_sub, degreeOf_neg_eq]
      exact hsecond
    · refine (degreeOf_sub_le_max _ _ _).trans (max_le ?_ hsecond)
      rw [C_mul_monomial, _root_.MvPolynomial.degreeOf_le_iff]
      intro m hm
      rw [_root_.MvPolynomial.mem_support_iff, coeff_monomial] at hm
      split_ifs at hm with hmeq
      · subst hmeq; omega
      · exact (hm rfl).elim
  conv_lhs => rw [G.as_sum, map_sum]
  rw [_root_.MvPolynomial.degreeOf_le_iff]
  intro m hm
  rcases Finset.mem_biUnion.mp (_root_.MvPolynomial.support_sum hm) with ⟨s, hs, hms⟩
  exact (_root_.MvPolynomial.monomial_le_degreeOf iw hms).trans (hmon s hs)

private noncomputable def walshLiebSokalIter {τ : Type*} :
    ∀ _d : ℕ, _root_.MvPolynomial (τ ⊕ Fin 2) ℝ →ₗ[ℝ] _root_.MvPolynomial (τ ⊕ Unit) ℝ
  | 0 =>
    (aeval (Sum.elim (X ∘ Sum.inl)
      (fun i : Fin 2 ↦ if i = 0 then X (Sum.inr ()) else 0))).toLinearMap
  | d + 1 => (walshLiebSokalIter d).comp (walshLiebSokalStep (d + 1))

private lemma isRealStable_walshLiebSokalIter {τ : Type*} [Finite τ] (d : ℕ)
    {G : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ} (hG : G.IsRealStable)
    (hdeg : G.degreeOf (Sum.inr 1) ≤ d) :
    (walshLiebSokalIter d G).IsRealStable := by
  classical
  induction d generalizing G with
  | zero =>
    let e : τ ⊕ Fin 2 ≃ (τ ⊕ Unit) ⊕ Unit :=
      { toFun := Sum.elim (Sum.inl ∘ Sum.inl)
          (fun i ↦ if i = 0 then Sum.inl (Sum.inr ()) else Sum.inr ())
        invFun := Sum.elim (Sum.elim Sum.inl (fun _ ↦ Sum.inr 0)) (fun _ ↦ Sum.inr 1)
        left_inv := fun k ↦ by
          rcases k with t | i
          · rfl
          · fin_cases i <;> rfl
        right_inv := fun k ↦ by
          rcases k with (t | ⟨⟩) | ⟨⟩ <;> rfl }
    have hrs0 : (aeval (Sum.elim X (fun _ : Unit ↦ (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ)))
        (_root_.MvPolynomial.rename e G)).IsRealStable := by
      have h := IsRealStable.evalZeroAt (Sum.inr ()) (IsRealStable.rename e hG)
      let proj : (τ ⊕ Unit) ⊕ Unit → τ ⊕ Unit := Sum.elim id (fun _ ↦ Sum.inr ())
      have hproj := IsRealStable.rename proj h
      have heq : _root_.MvPolynomial.rename proj
          (aeval (Function.update X (Sum.inr ())
            (0 : _root_.MvPolynomial ((τ ⊕ Unit) ⊕ Unit) ℝ)) (_root_.MvPolynomial.rename e G)) =
          aeval (Sum.elim X (fun _ : Unit ↦ (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ)))
            (_root_.MvPolynomial.rename e G) := by
        have hhom : (_root_.MvPolynomial.rename (R := ℝ) proj).comp
            (aeval (Function.update X (Sum.inr ())
              (0 : _root_.MvPolynomial ((τ ⊕ Unit) ⊕ Unit) ℝ))) =
            aeval (Sum.elim X (fun _ : Unit ↦ (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ))) :=
          _root_.MvPolynomial.algHom_ext fun u ↦ by
            rcases u with (t | ⟨⟩) | ⟨⟩ <;> simp [proj]
        exact AlgHom.congr_fun hhom (_root_.MvPolynomial.rename e G)
      rwa [← heq]
    have hmatch : walshLiebSokalIter 0 G =
        aeval (Sum.elim X (fun _ : Unit ↦ (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ)))
          (_root_.MvPolynomial.rename e G) := by
      change aeval (Sum.elim (X ∘ Sum.inl)
        (fun i : Fin 2 ↦ if i = 0 then X (Sum.inr ()) else 0)) G = _
      have hhom :
          (aeval (Sum.elim X (fun _ : Unit ↦ (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ)))).comp
            (_root_.MvPolynomial.rename (R := ℝ) e) =
            aeval (Sum.elim (X ∘ Sum.inl)
              (fun i : Fin 2 ↦ if i = 0 then X (Sum.inr ()) else 0)) :=
        _root_.MvPolynomial.algHom_ext fun k ↦ by
          rcases k with t | i
          · simp [e]
          · fin_cases i <;> simp [e]
      exact (AlgHom.congr_fun hhom G).symm
    rwa [hmatch]
  | succ d ih =>
    have hstep_rs := isRealStable_walshLiebSokalStep (Nat.succ_pos d) hG hdeg
    have hstep_deg : (walshLiebSokalStep (d + 1) G).degreeOf (Sum.inr 1) ≤ d := by
      simpa using degreeOf_walshLiebSokalStep_le (Nat.succ_pos d) hdeg
    exact ih hstep_rs hstep_deg

private lemma walshLiebSokalIter_term {τ : Type*} (d : ℕ) {k : ℕ} (hk : k ≤ d)
    (P : _root_.MvPolynomial τ ℝ) (H : _root_.MvPolynomial (τ ⊕ Unit) ℝ) :
    walshLiebSokalIter d
      (_root_.MvPolynomial.rename Sum.inl P * X (Sum.inr 1) ^ k *
        _root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2))) H) =
      (-1 : ℝ) ^ k • (_root_.MvPolynomial.rename Sum.inl P *
        (weylPderiv ℝ (Sum.inr ()) ^ k) H) := by
  induction d generalizing k H with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp only [walshLiebSokalIter, pow_zero, mul_one, one_smul, one_apply_eq_self,
      AlgHom.toLinearMap_apply, map_mul]
    have hP : aeval (Sum.elim (X ∘ Sum.inl)
        (fun i : Fin 2 ↦
          if i = 0 then X (Sum.inr ()) else (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ)))
        (_root_.MvPolynomial.rename Sum.inl P) = _root_.MvPolynomial.rename Sum.inl P := by
      have h : (aeval (Sum.elim (X ∘ Sum.inl)
          (fun i : Fin 2 ↦
            if i = 0 then X (Sum.inr ()) else (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ)))).comp
          (_root_.MvPolynomial.rename Sum.inl) = _root_.MvPolynomial.rename Sum.inl :=
        _root_.MvPolynomial.algHom_ext fun t ↦ by simp
      exact AlgHom.congr_fun h P
    have hH : aeval (Sum.elim (X ∘ Sum.inl)
        (fun i : Fin 2 ↦
          if i = 0 then X (Sum.inr ()) else (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ)))
        (_root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2))) H) = H := by
      have h : (aeval (Sum.elim (X ∘ Sum.inl)
          (fun i : Fin 2 ↦
            if i = 0 then X (Sum.inr ()) else (0 : _root_.MvPolynomial (τ ⊕ Unit) ℝ)))).comp
          (_root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2)))) =
          AlgHom.id ℝ _ :=
        _root_.MvPolynomial.algHom_ext fun u ↦ by
          cases u with | inl t => simp | inr v => cases v; simp
      exact AlgHom.congr_fun h H
    rw [hP, hH]
  | succ d ih =>
    let emb0 : τ ⊕ Unit → τ ⊕ Fin 2 := Sum.map id (fun _ ↦ 0)
    have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hpd_inl_1 : _root_.MvPolynomial.pderiv (Sum.inr (1 : Fin 2))
        (_root_.MvPolynomial.rename (Sum.inl : τ → τ ⊕ Fin 2) P) = 0 :=
      pderiv_rename_eq_zero_of_forall_ne (Sum.inl : τ → τ ⊕ Fin 2)
        (Sum.inr (1 : Fin 2)) (fun _ ↦ nofun) P
    have hpd_inl_0 : _root_.MvPolynomial.pderiv (Sum.inr (0 : Fin 2))
        (_root_.MvPolynomial.rename (Sum.inl : τ → τ ⊕ Fin 2) P) = 0 :=
      pderiv_rename_eq_zero_of_forall_ne (Sum.inl : τ → τ ⊕ Fin 2)
        (Sum.inr (0 : Fin 2)) (fun _ ↦ nofun) P
    have hpd_emb0_1 : _root_.MvPolynomial.pderiv (Sum.inr (1 : Fin 2))
        (_root_.MvPolynomial.rename emb0 H) = 0 :=
      pderiv_rename_eq_zero_of_forall_ne emb0 (Sum.inr (1 : Fin 2))
        (fun u ↦ by cases u with | inl _ => nofun | inr v => cases v; nofun) H
    have hpd_emb0_0 : _root_.MvPolynomial.pderiv (Sum.inr (0 : Fin 2))
        (_root_.MvPolynomial.rename emb0 H) =
        _root_.MvPolynomial.rename emb0 (_root_.MvPolynomial.pderiv (Sum.inr ()) H) :=
      pderiv_rename_of_injOn emb0 (Sum.inr ())
        (fun u hu ↦ by cases u with | inl _ => cases hu | inr v => cases v; rfl) H
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, mul_one, one_smul, one_apply_eq_self]
      let G₀ := _root_.MvPolynomial.rename Sum.inl P * _root_.MvPolynomial.rename emb0 H
      have hpdW : _root_.MvPolynomial.pderiv (Sum.inr 1) G₀ = 0 := by
        dsimp only [G₀]
        rw [_root_.MvPolynomial.pderiv_mul, hpd_inl_1, hpd_emb0_1, zero_mul, mul_zero, add_zero]
      have hstep0 : walshLiebSokalStep (d + 1) G₀ = G₀ := by
        change G₀ - C (1 / ((d + 1 : ℕ) : ℝ)) *
          (X (Sum.inr 1) * _root_.MvPolynomial.pderiv (Sum.inr 1) G₀ +
            _root_.MvPolynomial.pderiv (Sum.inr 0)
              (_root_.MvPolynomial.pderiv (Sum.inr 1) G₀)) = G₀
        rw [hpdW, map_zero, mul_zero, add_zero, mul_zero, sub_zero]
      have ih0 := ih (Nat.zero_le d) H
      simp only [pow_zero, mul_one, one_smul, one_apply_eq_self] at ih0
      rw [walshLiebSokalIter, LinearMap.comp_apply, hstep0, ih0]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hk'_le : k' ≤ d := Nat.le_of_succ_le_succ hk
      let Gk1 := _root_.MvPolynomial.rename Sum.inl P * X (Sum.inr 1) ^ (k' + 1) *
        _root_.MvPolynomial.rename emb0 H
      let Gk := _root_.MvPolynomial.rename Sum.inl P * X (Sum.inr 1) ^ k' *
        _root_.MvPolynomial.rename emb0 H
      have hpdW : _root_.MvPolynomial.pderiv (Sum.inr 1) Gk1 = C ((k' + 1 : ℕ) : ℝ) * Gk := by
        dsimp only [Gk1, Gk]
        rw [_root_.MvPolynomial.pderiv_mul, hpd_emb0_1, mul_zero, add_zero,
          _root_.MvPolynomial.pderiv_mul, hpd_inl_1, zero_mul, zero_add,
          _root_.MvPolynomial.pderiv_pow, _root_.MvPolynomial.pderiv_X_self, Nat.add_sub_cancel]
        simp only [map_natCast, mul_one]
        ring
      have hpdyW : _root_.MvPolynomial.pderiv (Sum.inr 0) (C ((k' + 1 : ℕ) : ℝ) * Gk) =
          C ((k' + 1 : ℕ) : ℝ) *
            (_root_.MvPolynomial.rename Sum.inl P * X (Sum.inr 1) ^ k' *
              _root_.MvPolynomial.rename emb0 (_root_.MvPolynomial.pderiv (Sum.inr ()) H)) := by
        rw [_root_.MvPolynomial.pderiv_C_mul]
        congr 1
        dsimp only [Gk]
        rw [_root_.MvPolynomial.pderiv_mul, hpd_emb0_0, _root_.MvPolynomial.pderiv_mul, hpd_inl_0,
          zero_mul, zero_add]
        have hX0 : _root_.MvPolynomial.pderiv (Sum.inr 0)
            ((X (Sum.inr 1) : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ) ^ k') = 0 := by
          cases k' with
          | zero => simp
          | succ m =>
            have h10 : (Sum.inr (1 : Fin 2) : τ ⊕ Fin 2) ≠ Sum.inr 0 :=
              fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj h)
            rw [_root_.MvPolynomial.pderiv_pow, _root_.MvPolynomial.pderiv_X_of_ne h10, mul_zero]
        rw [hX0, mul_zero, zero_mul, zero_add]
      have hstep : walshLiebSokalStep (d + 1) Gk1 =
          (1 - ((k' + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) • Gk1 -
          (((k' + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) •
            (_root_.MvPolynomial.rename Sum.inl P * X (Sum.inr 1) ^ k' *
              _root_.MvPolynomial.rename emb0 (_root_.MvPolynomial.pderiv (Sum.inr ()) H)) := by
        change Gk1 - C (1 / ((d + 1 : ℕ) : ℝ)) *
          (X (Sum.inr 1) * _root_.MvPolynomial.pderiv (Sum.inr 1) Gk1 +
            _root_.MvPolynomial.pderiv (Sum.inr 0)
              (_root_.MvPolynomial.pderiv (Sum.inr 1) Gk1)) = _
        rw [hpdW, hpdyW]
        dsimp only [Gk1, Gk]
        simp only [Algebra.smul_def, algebraMap_eq, div_eq_mul_inv, one_mul, map_sub, map_mul,
          map_one, map_natCast, pow_succ]
        ring
      change (walshLiebSokalIter (d + 1)) Gk1 = _
      rw [walshLiebSokalIter, LinearMap.comp_apply, hstep, map_sub, map_smul, map_smul]
      have hpow_succ : (weylPderiv ℝ (Sum.inr ()) ^ (k' + 1)) H =
          (weylPderiv ℝ (Sum.inr ()) ^ k') (_root_.MvPolynomial.pderiv (Sum.inr ()) H) := by
        rw [pow_succ, mul_apply_eq_comp, weylPderiv_apply]
      rw [ih hk'_le (_root_.MvPolynomial.pderiv (Sum.inr ()) H), ← hpow_succ]
      by_cases hkd : k' = d
      · subst hkd
        rw [div_self hd_ne, sub_self, zero_smul, zero_sub, one_smul, ← neg_smul]
        congr 1; rw [pow_succ]; ring
      · have hk1_le : k' + 1 ≤ d := by omega
        dsimp only [Gk1]
        rw [ih hk1_le H, pow_succ]
        set α_c : ℝ := ((k' + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)
        set V := _root_.MvPolynomial.rename Sum.inl P *
          (weylPderiv ℝ (Sum.inr ()) ^ (k' + 1)) H
        calc (1 - α_c) • ((-1 : ℝ) ^ k' * -1) • V - α_c • (-1 : ℝ) ^ k' • V
            = (((1 - α_c) * ((-1 : ℝ) ^ k' * -1) - α_c * (-1 : ℝ) ^ k') • V) := by
              rw [smul_smul, smul_smul, ← sub_smul]
          _ = ((-1 : ℝ) ^ k' * -1) • V := by congr 1; ring

end OneCoordReduction

/-! ### 2. Normal-Ordered Weyl Differential Operators, Symbols, and Sufficiency -/

section WeylSymbolAndSufficiency

/-- Finite-order polynomial differential operator on `MvPolynomial σ R` represented in normal form
`T = ∑_{(α, β)} c(α, β) z^α ∂^β`. -/
@[expose] noncomputable def weylSeriesOp {σ R : Type*} [CommSemiring R]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) : Module.End R (_root_.MvPolynomial σ R) :=
  c.sum fun ab coeff ↦ LinearMap.mulLeft R (monomial ab.1 coeff) * weylPderivMonomial R ab.2

/-- Definitional formula for `PaperLib.MvPolynomial.weylSeriesOp` on a multivariate polynomial. -/
lemma weylSeriesOp_def {σ R : Type*} [CommSemiring R]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) (f : _root_.MvPolynomial σ R) :
    weylSeriesOp c f =
      (c.sum fun ab coeff ↦
        LinearMap.mulLeft R (monomial ab.1 coeff) * weylPderivMonomial R ab.2) f := rfl

/-- The zero coefficient family defines the zero differential operator. -/
@[simp]
lemma weylSeriesOp_zero {σ R : Type*} [CommSemiring R] :
    weylSeriesOp (0 : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) = 0 := by
  simp [weylSeriesOp]

/-- The bivariate polynomial symbol `F_T(z, w) = ∑_{(α, β)} c(α, β) z^α w^β` in
`MvPolynomial (σ ⊕ σ) R` of `PaperLib.MvPolynomial.weylSeriesOp c`. -/
@[expose] noncomputable def weylSymbol {σ R : Type*} [CommSemiring R]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) : _root_.MvPolynomial (σ ⊕ σ) R :=
  c.sum fun ab coeff ↦
    C coeff * _root_.MvPolynomial.rename Sum.inl (monomial ab.1 (1 : R)) *
      _root_.MvPolynomial.rename Sum.inr (monomial ab.2 (1 : R))

/-- Definitional formula for the bivariate Weyl symbol `PaperLib.MvPolynomial.weylSymbol c`. -/
lemma weylSymbol_def {σ R : Type*} [CommSemiring R]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) :
    weylSymbol c = c.sum fun ab coeff ↦
      C coeff * _root_.MvPolynomial.rename Sum.inl (monomial ab.1 (1 : R)) *
        _root_.MvPolynomial.rename Sum.inr (monomial ab.2 (1 : R)) := rfl

/-- The Weyl symbol of the zero coefficient family is `0`. -/
@[simp]
lemma weylSymbol_zero {σ R : Type*} [CommSemiring R] :
    weylSymbol (0 : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) = 0 := by
  simp [weylSymbol]

/-- The reflected bivariate polynomial symbol `F_T(z, -w) = ∑_{(α, β)} c(α, β) z^α (-w)^β` in
`MvPolynomial (σ ⊕ σ) R`, whose real stability governs real-stability preservation of
`PaperLib.MvPolynomial.weylSeriesOp c` by Borcea–Brändén's theorem. -/
@[expose] noncomputable def weylReflectedSymbol {σ R : Type*} [CommRing R]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) : _root_.MvPolynomial (σ ⊕ σ) R :=
  aeval (Sum.elim (X ∘ Sum.inl) (fun i ↦ -X (Sum.inr i))) (weylSymbol c)

/-- Definitional formula for the reflected Weyl symbol
`PaperLib.MvPolynomial.weylReflectedSymbol c`. -/
lemma weylReflectedSymbol_def {σ R : Type*} [CommRing R]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) :
    weylReflectedSymbol c =
      aeval (Sum.elim (X ∘ Sum.inl) (fun i ↦ -X (Sum.inr i))) (weylSymbol c) := rfl

/-- The reflected Weyl symbol of the zero coefficient family is `0`. -/
@[simp]
lemma weylReflectedSymbol_zero {σ R : Type*} [CommRing R] :
    weylReflectedSymbol (0 : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ R) = 0 := by
  simp [weylReflectedSymbol]

/-- Evaluation of `PaperLib.MvPolynomial.weylSymbol c` on a pair of tuples `(z, w)` in an
`ℝ`-algebra. -/
lemma aeval_weylSymbol {σ : Type*} {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) (z w : σ → A) :
    aeval (Sum.elim z w) (weylSymbol c) =
      c.sum fun ab coeff ↦
        algebraMap ℝ A coeff * aeval z (monomial ab.1 (1 : ℝ)) *
          aeval w (monomial ab.2 (1 : ℝ)) := by
  rw [weylSymbol_def, Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp [aeval_rename]

/-- Evaluation of `PaperLib.MvPolynomial.weylReflectedSymbol c` at `(z, w)` equals
`PaperLib.MvPolynomial.weylSymbol c` at `(z, -w)`. -/
lemma aeval_weylReflectedSymbol {σ : Type*} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) (z w : σ → A) :
    aeval (Sum.elim z w) (weylReflectedSymbol c) =
      aeval (Sum.elim z (-w)) (weylSymbol c) := by
  rw [weylReflectedSymbol_def]
  change ((aeval (Sum.elim z w)).comp
    (aeval (Sum.elim (X ∘ Sum.inl) (fun i : σ ↦ -X (Sum.inr i))))) (weylSymbol c) = _
  have h : ((aeval (Sum.elim z w)).comp
      (aeval (Sum.elim (X ∘ Sum.inl) (fun i : σ ↦ -X (Sum.inr i)))) :
        _root_.MvPolynomial (σ ⊕ σ) ℝ →ₐ[ℝ] A) =
      aeval (Sum.elim z (-w)) :=
    _root_.MvPolynomial.algHom_ext fun k ↦ by cases k <;> simp
  exact AlgHom.congr_fun h (weylSymbol c)

private noncomputable def restrictBeta {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Finset σ) (β : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ S then β i else 0

private noncomputable def weylStagePoly {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) (f : _root_.MvPolynomial σ ℝ) (S : Finset σ) :
    _root_.MvPolynomial ((σ ⊕ σ) ⊕ σ) ℝ :=
  c.sum fun ab coeff ↦
    C coeff * _root_.MvPolynomial.rename (fun j ↦ Sum.inl (Sum.inl j)) (monomial ab.1 (1 : ℝ)) *
      (∏ j ∈ S, (-X (Sum.inr j)) ^ ab.2 j) *
      _root_.MvPolynomial.rename (fun j ↦ Sum.inl (Sum.inr j))
        (weylPderivMonomial ℝ (restrictBeta (Finset.univ \ S) ab.2) f)

private def weylEraseEquiv {σ : Type*} [DecidableEq σ] (i₀ : σ) :
    ((σ ⊕ σ) ⊕ σ) ≃ (σ ⊕ ({j : σ // j ≠ i₀} ⊕ {j : σ // j ≠ i₀})) ⊕ Fin 2 where
  toFun
    | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl j)
    | Sum.inl (Sum.inr j) =>
        if hj : j = i₀ then Sum.inr 0 else Sum.inl (Sum.inr (Sum.inl ⟨j, hj⟩))
    | Sum.inr j =>
        if hj : j = i₀ then Sum.inr 1 else Sum.inl (Sum.inr (Sum.inr ⟨j, hj⟩))
  invFun
    | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl j)
    | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inr j.1)
    | Sum.inl (Sum.inr (Sum.inr j)) => Sum.inr j.1
    | Sum.inr idx => if idx = 0 then Sum.inl (Sum.inr i₀) else Sum.inr i₀
  left_inv k := by
    rcases k with (j | j) | j
    · rfl
    · dsimp only; split_ifs with hj
      · subst hj; rfl
      · rfl
    · dsimp only; split_ifs with hj
      · subst hj; rfl
      · rfl
  right_inv u := by
    rcases u with (j | (⟨j, hj⟩ | ⟨j, hj⟩)) | idx
    · rfl
    · simp [hj]
    · simp [hj]
    · fin_cases idx <;> simp

private lemma degreeOf_weylStageTerm_le {τ : Type*}
    (P : _root_.MvPolynomial τ ℝ) (H : _root_.MvPolynomial (τ ⊕ Unit) ℝ) (m : ℕ) :
    ((-1 : ℝ) ^ m •
      (_root_.MvPolynomial.rename Sum.inl P * X (Sum.inr (1 : Fin 2)) ^ m *
        _root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2))) H)).degreeOf
      (Sum.inr 1) ≤ m := by
  classical
  refine (degreeOf_smul_le _ _ _).trans ?_
  refine (_root_.MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hH0 : (_root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2))) H).degreeOf
      (Sum.inr 1) = 0 :=
    degreeOf_rename_eq_zero_of_forall_ne _ (Sum.inr (1 : Fin 2))
      (fun u ↦ by
        cases u with
        | inl _ => exact Sum.inl_ne_inr
        | inr _ => exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj h)) _
  rw [hH0, add_zero]
  refine (_root_.MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hP0 : (_root_.MvPolynomial.rename (Sum.inl : τ → τ ⊕ Fin 2) P).degreeOf (Sum.inr 1) = 0 :=
    degreeOf_rename_eq_zero_of_forall_ne _ (Sum.inr (1 : Fin 2)) (fun _ ↦ Sum.inl_ne_inr) _
  rw [hP0, zero_add]
  have hX1 := degreeOf_X_le_one (α := τ ⊕ Fin 2) (Sum.inr 1) (Sum.inr 1)
  exact (_root_.MvPolynomial.degreeOf_pow_le _ _ _).trans (by nlinarith)

private lemma isRealStable_weylStagePoly_erase {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) (f : _root_.MvPolynomial σ ℝ)
    {S' : Finset σ} {i₀ : σ} (hi₀ : i₀ ∉ S')
    (hS : (weylStagePoly c f (insert i₀ S')).IsRealStable) :
    (weylStagePoly c f S').IsRealStable := by
  let σ_ne := {j : σ // j ≠ i₀}
  let τ := σ ⊕ (σ_ne ⊕ σ_ne)
  let e : ((σ ⊕ σ) ⊕ σ) ≃ τ ⊕ Fin 2 := weylEraseEquiv i₀
  let back : τ ⊕ Unit → (σ ⊕ σ) ⊕ σ :=
    Sum.elim (fun t ↦ e.symm (Sum.inl t)) (fun _ ↦ Sum.inl (Sum.inr i₀))
  let d : ℕ := c.support.sup fun ab ↦ ab.2 i₀
  let zSub : σ → τ := Sum.inl
  let wSub (j : σ) (hj : j ∈ S') : τ :=
    Sum.inr (Sum.inr ⟨j, fun h ↦ hi₀ (h ▸ hj)⟩)
  let yMap : σ → τ ⊕ Unit := fun j ↦
    if hj : j = i₀ then Sum.inr () else Sum.inl (Sum.inr (Sum.inl ⟨j, hj⟩))
  let P_rest (ab : (σ →₀ ℕ) × (σ →₀ ℕ)) : _root_.MvPolynomial τ ℝ :=
    C (c ab) * _root_.MvPolynomial.rename zSub (monomial ab.1 (1 : ℝ)) *
      ∏ j ∈ S'.attach, (-X (wSub j.1 j.2)) ^ ab.2 j.1
  let H_y (ab : (σ →₀ ℕ) × (σ →₀ ℕ)) : _root_.MvPolynomial (τ ⊕ Unit) ℝ :=
    _root_.MvPolynomial.rename yMap
      (weylPderivMonomial ℝ (restrictBeta (Finset.univ \ insert i₀ S') ab.2) f)
  have he_wi0 : e (Sum.inr i₀) = Sum.inr 1 := by simp [e, weylEraseEquiv]
  have he_wj : ∀ (j : σ) (hj : j ∈ S'), e (Sum.inr j) = Sum.inl (wSub j hj) := fun j hj ↦ by
    dsimp only [e, weylEraseEquiv, Equiv.coe_fn_mk, wSub]
    split_ifs with h
    · exact absurd (h ▸ hj) hi₀
    · rfl
  have hterm_eq : ∀ ab ∈ c.support,
      _root_.MvPolynomial.rename e
        (C (c ab) *
          _root_.MvPolynomial.rename (fun j ↦ Sum.inl (Sum.inl j)) (monomial ab.1 (1 : ℝ)) *
          (∏ j ∈ insert i₀ S', (-X (Sum.inr j)) ^ ab.2 j) *
          _root_.MvPolynomial.rename (fun j ↦ Sum.inl (Sum.inr j))
            (weylPderivMonomial ℝ (restrictBeta (Finset.univ \ insert i₀ S') ab.2) f)) =
        (-1 : ℝ) ^ (ab.2 i₀) •
          (_root_.MvPolynomial.rename Sum.inl (P_rest ab) * X (Sum.inr 1) ^ (ab.2 i₀) *
            _root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2))) (H_y ab)) := by
    intro ab _
    rw [Finset.prod_insert hi₀]
    have hz_eq : _root_.MvPolynomial.rename e
        (_root_.MvPolynomial.rename (fun j : σ ↦ (Sum.inl (Sum.inl j) : (σ ⊕ σ) ⊕ σ))
          (monomial ab.1 (1 : ℝ))) =
        _root_.MvPolynomial.rename Sum.inl
          (_root_.MvPolynomial.rename zSub (monomial ab.1 (1 : ℝ))) := by
      rw [rename_rename, rename_rename]; rfl
    have hw_i0 : _root_.MvPolynomial.rename e
        ((-X (Sum.inr i₀) : _root_.MvPolynomial ((σ ⊕ σ) ⊕ σ) ℝ) ^ ab.2 i₀) =
        C ((-1 : ℝ) ^ ab.2 i₀) * (X (Sum.inr 1) : _root_.MvPolynomial (τ ⊕ Fin 2) ℝ) ^ ab.2 i₀ := by
      rw [map_pow, map_neg, rename_X, he_wi0, neg_eq_neg_one_mul, mul_pow, ← C_1,
        ← map_neg, ← map_pow]
    have hw_rest : _root_.MvPolynomial.rename e
        (∏ j ∈ S', (-X (Sum.inr j) : _root_.MvPolynomial ((σ ⊕ σ) ⊕ σ) ℝ) ^ ab.2 j) =
        _root_.MvPolynomial.rename Sum.inl
          (∏ j ∈ S'.attach, (-X (wSub j.1 j.2) : _root_.MvPolynomial τ ℝ) ^ ab.2 j.1) := by
      rw [← Finset.prod_attach S', map_prod, map_prod]
      refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      rw [map_pow, map_neg, rename_X, he_wj j hj, map_pow, map_neg, rename_X]
    have hy_eq : _root_.MvPolynomial.rename e
        (_root_.MvPolynomial.rename (fun j : σ ↦ (Sum.inl (Sum.inr j) : (σ ⊕ σ) ⊕ σ))
          (weylPderivMonomial ℝ (restrictBeta (Finset.univ \ insert i₀ S') ab.2) f)) =
        _root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2))) (H_y ab) := by
      dsimp only [H_y]
      rw [rename_rename, rename_rename]
      have hfn : (e : (σ ⊕ σ) ⊕ σ → τ ⊕ Fin 2) ∘ (fun j : σ ↦ Sum.inl (Sum.inr j)) =
          Sum.map id (fun _ : Unit ↦ (0 : Fin 2)) ∘ yMap := by
        ext j
        dsimp only [Function.comp_apply, e, weylEraseEquiv, Equiv.coe_fn_mk, yMap]
        split_ifs <;> rfl
      rw [hfn]
    rw [map_mul, map_mul, map_mul, map_mul, rename_C, hz_eq, hw_i0, hw_rest, hy_eq]
    dsimp only [P_rest]
    rw [map_mul, map_mul, rename_C, Algebra.smul_def, algebraMap_eq]
    ring
  have hdeg_e :
      (_root_.MvPolynomial.rename e (weylStagePoly c f (insert i₀ S'))).degreeOf (Sum.inr 1) ≤
        d := by
    dsimp only [weylStagePoly]
    rw [Finsupp.sum, map_sum, _root_.MvPolynomial.degreeOf_le_iff]
    intro m hm
    rcases Finset.mem_biUnion.mp (_root_.MvPolynomial.support_sum hm) with ⟨ab, hab, hmab⟩
    have hab_le : ab.2 i₀ ≤ d :=
      Finset.le_sup (f := fun ab : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ ab.2 i₀) hab
    rw [hterm_eq ab hab] at hmab
    have hdeg_term := degreeOf_weylStageTerm_le (P_rest ab) (H_y ab) (ab.2 i₀)
    exact (_root_.MvPolynomial.monomial_le_degreeOf (Sum.inr 1) hmab).trans
      (hdeg_term.trans hab_le)
  have hback_rs := IsRealStable.rename back
    (isRealStable_walshLiebSokalIter d (IsRealStable.rename e hS) hdeg_e)
  have hback_eq : _root_.MvPolynomial.rename back
      (walshLiebSokalIter d (_root_.MvPolynomial.rename e (weylStagePoly c f (insert i₀ S')))) =
      weylStagePoly c f S' := by
    dsimp only [weylStagePoly]
    rw [Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab_le : ab.2 i₀ ≤ d :=
      Finset.le_sup (f := fun ab : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ ab.2 i₀) hab
    rw [hterm_eq ab hab, map_smul, walshLiebSokalIter_term d hab_le (P_rest ab) (H_y ab),
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, map_mul]
    have hP_back :
        _root_.MvPolynomial.rename back (_root_.MvPolynomial.rename Sum.inl (P_rest ab)) =
          C (c ab) *
            _root_.MvPolynomial.rename (fun j ↦ Sum.inl (Sum.inl j)) (monomial ab.1 (1 : ℝ)) *
            ∏ j ∈ S', (-X (Sum.inr j)) ^ ab.2 j := by
      dsimp only [P_rest]
      rw [← Finset.prod_attach S']
      simp only [map_mul, rename_C, map_prod, map_pow, map_neg, rename_X, rename_rename]
      rfl
    have hyMap_i0 : yMap i₀ = Sum.inr () := by simp [yMap]
    have hyMap_inj : ∀ j : σ, yMap j = yMap i₀ → j = i₀ := fun j hj ↦ by
      rw [hyMap_i0] at hj
      dsimp only [yMap] at hj
      split_ifs at hj with h
      · exact h
    have hpd_yMap : ∀ (r : ℕ) (q : _root_.MvPolynomial σ ℝ),
        (weylPderiv ℝ (Sum.inr ()) ^ r) (_root_.MvPolynomial.rename yMap q) =
          _root_.MvPolynomial.rename yMap ((weylPderiv ℝ i₀ ^ r) q) := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        intro q
        rw [pow_succ', mul_apply_eq_comp, ihr, pow_succ', mul_apply_eq_comp,
          weylPderiv_apply, weylPderiv_apply, ← hyMap_i0]
        exact pderiv_rename_of_injOn yMap i₀ hyMap_inj ((weylPderiv ℝ i₀ ^ r) q)
    have hH_back :
        _root_.MvPolynomial.rename back ((weylPderiv ℝ (Sum.inr ()) ^ ab.2 i₀) (H_y ab)) =
          _root_.MvPolynomial.rename (fun j ↦ Sum.inl (Sum.inr j))
            (weylPderivMonomial ℝ (restrictBeta (Finset.univ \ S') ab.2) f) := by
      dsimp only [H_y]
      rw [hpd_yMap, rename_rename]
      have hback_y : back ∘ yMap = fun j : σ ↦ (Sum.inl (Sum.inr j) : (σ ⊕ σ) ⊕ σ) := by
        ext j
        change back (yMap j) = Sum.inl (Sum.inr j)
        dsimp only [yMap]
        split_ifs with hj
        · subst hj; rfl
        · rfl
      rw [hback_y]
      congr 1
      have hbeta_split : restrictBeta (Finset.univ \ S') ab.2 =
          Finsupp.single i₀ (ab.2 i₀) + restrictBeta (Finset.univ \ insert i₀ S') ab.2 := by
        ext j
        simp only [restrictBeta, Finsupp.coe_equivFunOnFinite_symm, Finsupp.add_apply,
          Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · simp [hj]
      rw [hbeta_split, weylPderivMonomial_add, weylPderivMonomial_single, mul_apply_eq_comp]
    rw [hP_back, hH_back]
  rwa [← hback_eq]

/-- **Sufficiency of Borcea–Brändén's Symbol Criterion**: if the reflected symbol
`PaperLib.MvPolynomial.weylReflectedSymbol c` is real-stable, then
`PaperLib.MvPolynomial.weylSeriesOp c` preserves real stability on `MvPolynomial σ ℝ`. -/
theorem IsRealStable.weylSeriesOp_of_weylReflectedSymbol {σ : Type*} [Finite σ]
    {c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ} (hsym : (weylReflectedSymbol c).IsRealStable)
    {f : _root_.MvPolynomial σ ℝ} (hf : f.IsRealStable) :
    (weylSeriesOp c f).IsRealStable := by
  classical
  cases nonempty_fintype σ
  let zEmb : σ → (σ ⊕ σ) ⊕ σ := fun j ↦ Sum.inl (Sum.inl j)
  let yEmb : σ → (σ ⊕ σ) ⊕ σ := fun j ↦ Sum.inl (Sum.inr j)
  let wEmb : σ → (σ ⊕ σ) ⊕ σ := Sum.inr
  have hstage_univ : weylStagePoly c f Finset.univ =
      _root_.MvPolynomial.rename (Sum.map Sum.inl id) (weylReflectedSymbol c) *
        _root_.MvPolynomial.rename yEmb f := by
    have hr0 : ∀ β : σ →₀ ℕ, restrictBeta ((Finset.univ : Finset σ) \ Finset.univ) β = 0 := by
      intro β; ext i; simp [restrictBeta]
    have href : _root_.MvPolynomial.rename (Sum.map Sum.inl id) (weylReflectedSymbol c) =
        c.sum fun ab coeff ↦
          C coeff * _root_.MvPolynomial.rename zEmb (monomial ab.1 (1 : ℝ)) *
            ∏ j : σ, (-X (wEmb j)) ^ ab.2 j := by
      have hhom : (_root_.MvPolynomial.rename (R := ℝ) (Sum.map Sum.inl id)).comp
          (aeval (Sum.elim (X ∘ Sum.inl) (fun i : σ ↦ -X (Sum.inr i)))) =
          aeval (Sum.elim (X ∘ zEmb) (fun i : σ ↦ -X (wEmb i))) :=
        _root_.MvPolynomial.algHom_ext fun k ↦ by cases k <;> simp [zEmb, wEmb]
      change ((_root_.MvPolynomial.rename (R := ℝ) (Sum.map Sum.inl id)).comp
        (aeval (Sum.elim (X ∘ Sum.inl) (fun i : σ ↦ -X (Sum.inr i))))) (weylSymbol c) = _
      rw [hhom, weylSymbol_def, Finsupp.sum, map_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      simp only [map_mul, aeval_C, algebraMap_eq]
      congr 1
      · have hz : aeval (Sum.elim (X ∘ zEmb) (fun i : σ ↦ -X (wEmb i)))
            (_root_.MvPolynomial.rename Sum.inl (monomial ab.1 (1 : ℝ))) =
            _root_.MvPolynomial.rename zEmb (monomial ab.1 (1 : ℝ)) := by
          have h : (aeval (Sum.elim (X ∘ zEmb) (fun i : σ ↦ -X (wEmb i)))).comp
              (_root_.MvPolynomial.rename (R := ℝ) Sum.inl) =
              _root_.MvPolynomial.rename (R := ℝ) zEmb :=
            _root_.MvPolynomial.algHom_ext fun i ↦ by simp [zEmb]
          exact AlgHom.congr_fun h (monomial ab.1 (1 : ℝ))
        rw [hz]
      · rw [aeval_rename, aeval_monomial, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        rfl
    dsimp only [weylStagePoly]
    rw [href, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [hr0, weylPderivMonomial_zero, one_apply_eq_self]
  have huniv_rs : (weylStagePoly c f Finset.univ).IsRealStable := by
    rw [hstage_univ]
    exact (IsRealStable.rename _ hsym).mul (IsRealStable.rename _ hf)
  have hT_rs : ∀ T : Finset σ, (weylStagePoly c f (Finset.univ \ T)).IsRealStable := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using huniv_rs
    | insert i₀ T hi₀T ih =>
      let S' : Finset σ := Finset.univ \ insert i₀ T
      have hS_eq : Finset.univ \ T = insert i₀ S' := by
        ext j
        simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
        by_cases hji : j = i₀
        · subst hji; simp [hi₀T]
        · simp [hji]
      rw [hS_eq] at ih
      exact isRealStable_weylStagePoly_erase c f (by simp) ih
  have hempty_rs : (weylStagePoly c f ∅).IsRealStable := by
    simpa using hT_rs Finset.univ
  let diag : (σ ⊕ σ) ⊕ σ → σ := Sum.elim (Sum.elim id id) id
  have hdiag_rs := IsRealStable.rename diag hempty_rs
  have hdiag_eq :
      _root_.MvPolynomial.rename diag (weylStagePoly c f ∅) = weylSeriesOp c f := by
    dsimp only [weylStagePoly]
    rw [weylSeriesOp_def, Finsupp.sum, map_sum]
    conv_rhs => rw [Finsupp.sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    have hr_univ : restrictBeta (Finset.univ \ (∅ : Finset σ)) ab.2 = ab.2 := by
      ext j; simp [restrictBeta]
    have hz_id : diag ∘ zEmb = id := by ext j; rfl
    have hy_id : diag ∘ yEmb = id := by ext j; rfl
    simp only [Finset.prod_empty, mul_one, hr_univ, map_mul, rename_C, rename_rename]
    change C (c ab) *
        _root_.MvPolynomial.rename (diag ∘ zEmb) (monomial ab.1 (1 : ℝ)) *
        _root_.MvPolynomial.rename (diag ∘ yEmb) (weylPderivMonomial ℝ ab.2 f) =
      (LinearMap.mulLeft ℝ (monomial ab.1 (c ab)) * weylPderivMonomial ℝ ab.2) f
    simp only [hz_id, hy_id, rename_id, AlgHom.id_apply, mul_apply_eq_comp,
      LinearMap.mulLeft_apply, C_mul_monomial, mul_one]
  rwa [← hdiag_eq]

end WeylSymbolAndSufficiency

end PaperLib.MvPolynomial
