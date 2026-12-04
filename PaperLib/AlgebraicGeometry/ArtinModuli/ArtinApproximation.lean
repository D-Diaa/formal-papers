module

public import PaperLib.AlgebraicGeometry.ArtinModuli.NagataWeierstrass
public import PaperLib.AlgebraicGeometry.ArtinModuli.SeparableJacobian
public import PaperLib.RingTheory.Henselian.Multivariable

/-!
# Polynomial Artin Approximation over a Field

This module proves the polynomial Artin approximation theorem over an arbitrary field `k`:
for any finite system of polynomial equations `Q ℓ (X, Y) = 0` over `k` and any formal power
series solution `y : Fin M → k⟦X₀, …, X_{r-1}⟧`, there exists an approximate solution
`y' : Fin M → polyHensel k r` in the henselization of `k[X₀, …, X_{r-1}]` at
`(X₀, …, X_{r-1})` agreeing with `y` modulo `(X₀, …, X_{r-1})^N`.

## Proof architecture

By induction on the number of variables `r`:
1. The base case `r = 0` is immediate since `k⟦∅⟧ = k = polyHensel k 0`.
2. In the inductive step `r ↦ r + 1`:
   - `exists_triangular_jacobian_system` reduces `Q` to a square subsystem `g : Fin h → k[X, Y]`
     with nonvanishing `h × h` Jacobian determinant `δ` and a clearing multiplier `s`.
   - `exists_nagata_regular` applies a Nagata coordinate change `X₀ ↦ X₀`,
     `Xᵢ ↦ Xᵢ + X₀^(B^i)` making `δ(X, y)` `X₀`-regular.
   - `PowerSeries.exists_isWeierstrassFactorization` factors `δ(X, y) = w · u` with `w`
     distinguished of degree `d`.
   - If `d = 0`, `δ(X, y)` is a unit and multivariable Hensel's lemma lifts a polynomial
     truncation directly.
   - If `d ≥ 1`, Weierstrass division by `w ^ (N₀ + 2)` expresses the system as polynomial
     equations in `r` variables (via `weierstrass_poly_div_unique`), the induction hypothesis
     approximates the coefficients in `polyHensel k r`, and Cramer–Bourbaki multivariable Hensel
     lifting (`existsUnique_mvPolynomial_eval_eq_zero_of_det_nonZeroDivisors_of_le`) corrects the
     approximate solution in `polyHensel k (r + 1)`.

## Main declarations

- `TauCeti.Deformation.polynomial_artin_approximation`: Artin approximation for polynomial systems
  in `k⟦X₀, …, X_{r-1}⟧` with solutions in `polyHensel k r`.
-/

@[expose] public section

universe u

namespace TauCeti.Deformation

/-! ### 1. Congruence, Nagata Shift, and Specialization Helpers -/

section Helpers

private theorem eval₂Hom_sub_eval₂Hom_mem_ideal {k : Type u} [Field k] {σ R : Type*}
    [CommRing R] (φ : k →+* R) {I : Ideal R} {f₁ f₂ : σ → R}
    (hf : ∀ s, f₁ s - f₂ s ∈ I) (P : MvPolynomial σ k) :
    MvPolynomial.eval₂Hom φ f₁ P - MvPolynomial.eval₂Hom φ f₂ P ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  change ((Ideal.Quotient.mk I).comp (MvPolynomial.eval₂Hom φ f₁)) P =
    ((Ideal.Quotient.mk I).comp (MvPolynomial.eval₂Hom φ f₂)) P
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro s
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
    exact Ideal.Quotient.eq.mpr (hf s)

private theorem aeval_sub_aeval_mem_ideal {k : Type u} [Field k] {σ R : Type*}
    [CommRing R] [Algebra k R] {I : Ideal R} {f₁ f₂ : σ → R}
    (hf : ∀ s, f₁ s - f₂ s ∈ I) (P : MvPolynomial σ k) :
    MvPolynomial.aeval f₁ P - MvPolynomial.aeval f₂ P ∈ I :=
  eval₂Hom_sub_eval₂Hom_mem_ideal (algebraMap k R) hf P

private theorem aeval_X_eq_coe {k : Type u} [Field k] {r : ℕ} (p : MvPolynomial (Fin r) k) :
    MvPolynomial.aeval (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) k) p =
      (p : MvPowerSeries (Fin r) k) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]
    rfl
  | add p q hp hq => simp only [map_add, MvPolynomial.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.coe_mul,
      MvPolynomial.coe_X, hp]

private theorem pderiv_inr_rename_inl {k : Type u} [Field k] {r M : ℕ}
    (j : Fin M) (q : MvPolynomial (Fin r) k) :
    MvPolynomial.pderiv (Sum.inr j)
      (MvPolynomial.rename (Sum.inl : Fin r → Fin r ⊕ Fin M) q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X]
    simp

/-- The Nagata coordinate change acting on the `X`-variables of
`k[X₀, …, Xᵣ, Y₀, …, Y_{M-1}]` while fixing the `Y`-variables. -/
private noncomputable def nagataShiftPoly {k : Type u} [Field k] {r M : ℕ} (B : ℕ) :
    MvPolynomial (Fin (r + 1) ⊕ Fin M) k →ₐ[k] MvPolynomial (Fin (r + 1) ⊕ Fin M) k :=
  MvPolynomial.aeval
    (Sum.elim (fun t ↦ MvPolynomial.rename Sum.inl (nagataPolyFun (k := k) (r := r) B t))
      (fun j ↦ MvPolynomial.X (Sum.inr j)))

private theorem nagataPSEquiv_aeval {k : Type u} [Field k] {r M : ℕ}
    (B : ℕ) (hB : 1 ≤ B) (y : Fin M → MvPowerSeries (Fin (r + 1)) k)
    (P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k) :
    nagataPSEquiv B hB (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) P) =
      MvPolynomial.aeval (Sum.elim MvPowerSeries.X (nagataPSEquiv B hB ∘ y))
        (nagataShiftPoly B P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, AlgEquiv.commutes, nagataShiftPoly, AlgHom.commutes]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp =>
    simp only [map_mul, hp]
    congr 1
    cases t with
    | inl i =>
      simp only [MvPolynomial.aeval_X, Sum.elim_inl, nagataShiftPoly]
      rw [← MvPolynomial.coe_X, nagataPSEquiv_coe B hB, nagataPolyEquiv_X,
        MvPolynomial.aeval_rename]
      exact (aeval_X_eq_coe (nagataPolyFun B i)).symm
    | inr j =>
      simp [nagataShiftPoly]

private theorem nagataHenselEquiv_evalPolyHensel {k : Type u} [Field k] {r M : ℕ}
    (B : ℕ) (hB : 1 ≤ B) (y' : Fin M → polyHensel k (r + 1))
    (P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k) :
    nagataHenselEquiv B hB (evalPolyHensel y' P) =
      evalPolyHensel (nagataHenselEquiv B hB ∘ y') (nagataShiftPoly B P) := by
  apply polyHenselToPowerSeries_injective (r + 1)
  rw [polyHenselToPowerSeries_nagataHenselEquiv B hB, polyHenselToPowerSeries_evalPolyHensel,
    polyHenselToPowerSeries_evalPolyHensel, nagataPSEquiv_aeval B hB]
  have hfun : nagataPSEquiv B hB ∘ (polyHenselToPowerSeries (r + 1) ∘ y') =
      polyHenselToPowerSeries (r + 1) ∘ (nagataHenselEquiv B hB ∘ y') := by
    funext j
    exact (polyHenselToPowerSeries_nagataHenselEquiv B hB (y' j)).symm
  rw [hfun]

private theorem pderiv_inr_nagataShiftPoly {k : Type u} [Field k] {r M : ℕ}
    (B : ℕ) (j : Fin M) (P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k) :
    MvPolynomial.pderiv (Sum.inr j) (nagataShiftPoly B P) =
      nagataShiftPoly B (MvPolynomial.pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, hp]
    congr 2
    cases t with
    | inl i =>
      rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simp), map_zero]
      simp only [nagataShiftPoly, MvPolynomial.aeval_X, Sum.elim_inl]
      exact pderiv_inr_rename_inl j _
    | inr j' =>
      simp only [nagataShiftPoly, MvPolynomial.aeval_X, Sum.elim_inr, MvPolynomial.pderiv_X]
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]

private def spliceVec {α : Type*} {h M : ℕ}
    (a : Fin h → α) (z : Fin M → α) : Fin M → α :=
  fun j ↦ if hj : j.val < h then a ⟨j.val, hj⟩ else z j

private theorem spliceVec_self {α : Type*} {h M : ℕ} (hh : h ≤ M) (z : Fin M → α) :
    spliceVec (z ∘ Fin.castLE hh) z = z := by
  funext j
  dsimp only [spliceVec]
  split_ifs with hj
  · rfl
  · rfl

/-- Specialize the `X`-variables and the free `Y`-variables (`j ≥ h`) of a polynomial to elements
of `polyHensel k r`, leaving the first `h` variables `Y₀, …, Y_{h-1}` as indeterminates. -/
private noncomputable def fixFreeVars {k : Type u} [Field k] {r M : ℕ}
    (h : ℕ) (z : Fin M → polyHensel k r) :
    MvPolynomial (Fin r ⊕ Fin M) k →+* MvPolynomial (Fin h) (polyHensel k r) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp
      ((algebraMap (MvPolynomial (Fin r) k) (polyHensel k r)).comp MvPolynomial.C))
    (Sum.elim
      (fun i ↦ MvPolynomial.C (algebraMap (MvPolynomial (Fin r) k) (polyHensel k r)
        (MvPolynomial.X i)))
      (fun j ↦ if hj : j.val < h then MvPolynomial.X ⟨j.val, hj⟩ else MvPolynomial.C (z j)))

private theorem eval_fixFreeVars {k : Type u} [Field k] {r h M : ℕ}
    (z : Fin M → polyHensel k r) (a : Fin h → polyHensel k r)
    (P : MvPolynomial (Fin r ⊕ Fin M) k) :
    MvPolynomial.eval a (fixFreeVars h z P) = evalPolyHensel (spliceVec a z) P := by
  change ((MvPolynomial.eval a).comp (fixFreeVars h z)) P = evalPolyHensel (spliceVec a z) P
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [fixFreeVars]
  · intro t
    cases t with
    | inl i => simp [fixFreeVars]
    | inr j =>
      simp only [RingHom.comp_apply, fixFreeVars, MvPolynomial.eval₂Hom_X', Sum.elim_inr,
        evalPolyHensel_X_inr, spliceVec]
      split_ifs <;> simp

private theorem pderiv_fixFreeVars {k : Type u} [Field k] {r h M : ℕ}
    (hh : h ≤ M) (z : Fin M → polyHensel k r) (j : Fin h)
    (P : MvPolynomial (Fin r ⊕ Fin M) k) :
    MvPolynomial.pderiv j (fixFreeVars h z P) =
      fixFreeVars h z (MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [fixFreeVars]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, hp]
    congr 2
    cases t with
    | inl i =>
      rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simp), map_zero]
      simp [fixFreeVars]
    | inr j' =>
      simp only [fixFreeVars, MvPolynomial.eval₂Hom_X', Sum.elim_inr, MvPolynomial.pderiv_X]
      by_cases hj' : j'.val < h
      · rw [dite_eq_left hj', MvPolynomial.pderiv_X]
        have hiff : (⟨j'.val, hj'⟩ : Fin h) = j ↔
            (Sum.inr j' : Fin r ⊕ Fin M) = Sum.inr (Fin.castLE hh j) := by
          constructor
          · intro h1
            congr 1
            exact Fin.ext (by simpa using congrArg Fin.val h1)
          · intro h1
            have h2 := Sum.inr.inj h1
            exact Fin.ext (by simpa using congrArg Fin.val h2)
        by_cases heq : (⟨j'.val, hj'⟩ : Fin h) = j
        · rw [heq, Pi.single_eq_same, hiff.mp heq, Pi.single_eq_same, map_one]
        · rw [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne (mt hiff.mpr heq), map_zero]
      · rw [dite_eq_right hj', MvPolynomial.pderiv_C]
        have hne : (Sum.inr j' : Fin r ⊕ Fin M) ≠ Sum.inr (Fin.castLE hh j) := by
          intro h1
          have h2 : j'.val = j.val := by simpa using congrArg Fin.val (Sum.inr.inj h1)
          exact hj' (h2 ▸ j.isLt)
        rw [Pi.single_eq_of_ne hne, map_zero]

private theorem det_jacobiMatrixAt_fixFreeVars {k : Type u} [Field k] {r h M : ℕ}
    (hh : h ≤ M) (z : Fin M → polyHensel k r)
    (g : Fin h → MvPolynomial (Fin r ⊕ Fin M) k) :
    (TauCeti.jacobiMatrixAt (fun i ↦ fixFreeVars h z (g i)) (z ∘ Fin.castLE hh)).det =
      evalPolyHensel z (Matrix.det (Matrix.of fun (i j : Fin h) ↦
        MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g i))) := by
  rw [(evalPolyHensel z).map_det]
  congr 1
  ext i j
  simp only [TauCeti.jacobiMatrixAt_apply, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, pderiv_fixFreeVars hh, eval_fixFreeVars, spliceVec_self]

/-- Evaluate a polynomial in `k[X₀, …, Xᵣ, Y₀, …, Y_{M-1}]` in `Polynomial R` by sending
`X₀ ↦ X`, `X_{i+1} ↦ C (x i)`, and `Yⱼ ↦ r_pol j`. -/
private noncomputable def evalInPoly {k : Type u} [Field k] {r M : ℕ} {R : Type*} [CommRing R]
    (φ : k →+* R) (x : Fin r → R) (r_pol : Fin M → Polynomial R) :
    MvPolynomial (Fin (r + 1) ⊕ Fin M) k →+* Polynomial R :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp φ)
    (Sum.elim (Fin.cases Polynomial.X (fun i ↦ Polynomial.C (x i))) r_pol)

private theorem map_evalInPoly {k : Type u} [Field k] {r M : ℕ} {R S : Type*}
    [CommRing R] [CommRing S] (φ : k →+* R) (x : Fin r → R) (r_pol : Fin M → Polynomial R)
    (ψ : R →+* S) (P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k) :
    (evalInPoly φ x r_pol P).map ψ =
      evalInPoly (ψ.comp φ) (ψ ∘ x) (fun j ↦ (r_pol j).map ψ) P := by
  change ((Polynomial.mapRingHom ψ).comp (evalInPoly φ x r_pol)) P = _
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [evalInPoly]
  · intro t
    cases t with
    | inl s =>
      refine Fin.cases ?_ (fun i ↦ ?_) s
      · simp [evalInPoly]
      · simp [evalInPoly]
    | inr j =>
      simp [evalInPoly]

private theorem coe_evalInPoly_sub_finSuccEquiv_mem {k : Type u} [Field k] {r M : ℕ}
    {I : Ideal (PowerSeries (MvPowerSeries (Fin r) k))}
    (r_hat : Fin M → Polynomial (MvPowerSeries (Fin r) k))
    (y : Fin M → MvPowerSeries (Fin (r + 1)) k)
    (hr : ∀ j, (r_hat j : PowerSeries (MvPowerSeries (Fin r) k)) -
      MvPowerSeries.finSuccEquiv k r (y j) ∈ I)
    (P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k) :
    ((evalInPoly (MvPowerSeries.C : k →+* MvPowerSeries (Fin r) k)
        MvPowerSeries.X r_hat P : Polynomial (MvPowerSeries (Fin r) k)) :
        PowerSeries (MvPowerSeries (Fin r) k)) -
      MvPowerSeries.finSuccEquiv k r (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) P) ∈ I := by
  let P_r := MvPowerSeries (Fin r) k
  let φ₀ : k →+* PowerSeries P_r := PowerSeries.C.comp MvPowerSeries.C
  let f₁ : Fin (r + 1) ⊕ Fin M → PowerSeries P_r :=
    Sum.elim (Fin.cases PowerSeries.X (fun i ↦ PowerSeries.C (MvPowerSeries.X i)))
      (fun j ↦ (r_hat j : PowerSeries P_r))
  let f₂ : Fin (r + 1) ⊕ Fin M → PowerSeries P_r :=
    Sum.elim (Fin.cases PowerSeries.X (fun i ↦ PowerSeries.C (MvPowerSeries.X i)))
      (fun j ↦ MvPowerSeries.finSuccEquiv k r (y j))
  have h1 : ((evalInPoly (MvPowerSeries.C : k →+* P_r) MvPowerSeries.X r_hat P :
      Polynomial P_r) : PowerSeries P_r) = MvPolynomial.eval₂Hom φ₀ f₁ P := by
    change ((Polynomial.coeToPowerSeries.ringHom (R := P_r)).comp
      (evalInPoly (MvPowerSeries.C : k →+* P_r) MvPowerSeries.X r_hat)) P = _
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalInPoly, φ₀]
    · intro t
      cases t with
      | inl s =>
        refine Fin.cases (by simp [evalInPoly, f₁]) (fun i ↦ by simp [evalInPoly, f₁]) s
      | inr j => simp [evalInPoly, f₁]
  have h2 : MvPowerSeries.finSuccEquiv k r (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) P) =
      MvPolynomial.eval₂Hom φ₀ f₂ P := by
    change ((MvPowerSeries.finSuccEquiv k r).toRingHom.comp
      (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y)).toRingHom) P = _
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      change MvPowerSeries.finSuccEquiv k r
          (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) (MvPolynomial.C c)) =
        PowerSeries.C (MvPowerSeries.C c)
      rw [MvPolynomial.aeval_C]
      exact MvPowerSeries.finSuccEquiv_C c
    · intro t
      cases t with
      | inl s =>
        refine Fin.cases ?_ (fun i ↦ ?_) s
        · simp [f₂, MvPowerSeries.finSuccEquiv_X_zero]
        · simp [f₂, MvPowerSeries.finSuccEquiv_X_succ]
      | inr j =>
        simp [f₂]
  rw [h1, h2]
  refine eval₂Hom_sub_eval₂Hom_mem_ideal φ₀ (fun t ↦ ?_) P
  cases t with
  | inl s => simp [f₁, f₂]
  | inr j => exact hr j

private theorem polyHenselSuccLift_evalInPoly {k : Type u} [Field k] {r M : ℕ}
    (r_bar : Fin M → Polynomial (polyHensel k r))
    (P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k) :
    polyHenselSuccLift r
        (evalInPoly
          ((algebraMap (MvPolynomial (Fin r) k) (polyHensel k r)).comp MvPolynomial.C)
          (fun i ↦ algebraMap (MvPolynomial (Fin r) k) (polyHensel k r) (MvPolynomial.X i))
          r_bar P) =
      evalPolyHensel (fun j ↦ polyHenselSuccLift r (r_bar j)) P := by
  change ((polyHenselSuccLift r).comp
    (evalInPoly
      ((algebraMap (MvPolynomial (Fin r) k) (polyHensel k r)).comp MvPolynomial.C)
      (fun i ↦ algebraMap (MvPolynomial (Fin r) k) (polyHensel k r) (MvPolynomial.X i))
      r_bar)) P = _
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [evalInPoly]
  · intro t
    cases t with
    | inl s =>
      refine Fin.cases ?_ (fun i ↦ ?_) s
      · simp [evalInPoly]
      · simp [evalInPoly]
    | inr j =>
      simp [evalInPoly]

private theorem finSuccEquiv_symm_mem_pow_of_coeff_mem_pow {k : Type u} [Field k] {r N₀ : ℕ}
    {f : PowerSeries (MvPowerSeries (Fin r) k)}
    (hf : ∀ n, PowerSeries.coeff n f ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ N₀) :
    (MvPowerSeries.finSuccEquiv k r).symm f ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ N₀ := by
  rw [mem_pow_maximalIdeal_mvPowerSeries_iff]
  intro d hd
  let d' : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ d i.succ)
  have hcons : Finsupp.cons (d 0) d' = d := by
    ext s
    refine Fin.cases ?_ (fun i ↦ ?_) s
    · simp
    · simp [d']
  have hsum : d'.sum (fun _ e ↦ e) < N₀ := by
    have hle : d'.sum (fun _ e ↦ e) ≤ d.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
        Fin.sum_univ_succ]
      have htail : ∑ i : Fin r, d' i = ∑ i : Fin r, d i.succ :=
        Finset.sum_congr rfl fun i _ ↦ by simp [d']
      omega
    exact lt_of_le_of_lt hle hd
  rw [← hcons, ← MvPowerSeries.coeff_coeff_finSuccEquiv, AlgEquiv.apply_symm_apply]
  exact (mem_pow_maximalIdeal_mvPowerSeries_iff N₀ _).mp (hf (d 0)) d' hsum

private theorem coeff_fin_sum_C_mul_X_pow {R : Type*} [CommRing R] {N : ℕ}
    (c : Fin N → R) (n : ℕ) :
    (∑ t : Fin N, Polynomial.C (c t) * Polynomial.X ^ t.val).coeff n =
      if hn : n < N then c ⟨n, hn⟩ else 0 := by
  change (Polynomial.lcoeff R n) (∑ t : Fin N, Polynomial.C (c t) * Polynomial.X ^ t.val) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro t _ ht
      have hne : n ≠ t.val := fun h ↦ ht (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun t _ ↦ by
      have hne : n ≠ t.val := by omega
      simp [hne]

private theorem isUnit_of_sub_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} (hb : IsUnit b) (hab : a - b ∈ IsLocalRing.maximalIdeal R) : IsUnit a := by
  by_contra ha
  have ha_mem : a ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal a).mpr ha
  have hb_mem : b ∈ IsLocalRing.maximalIdeal R := by
    have heq : b = a - (a - b) := by ring
    rw [heq]
    exact Ideal.sub_mem _ ha_mem hab
  exact (IsLocalRing.mem_maximalIdeal b).mp hb_mem hb

private theorem map_polynomial_eq_zero_of_coeff_lt {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (P : Polynomial R) {D : ℕ} (hD : P.natDegree < D)
    (hcoeff : ∀ n < D, ψ (P.coeff n) = 0) :
    P.map ψ = 0 := by
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_zero]
  by_cases hn : n < D
  · exact hcoeff n hn
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

private theorem evalPolyHensel_rename_inr {k : Type u} [Field k] {r M : ℕ}
    (e : Fin M ≃ Fin M) (y' : Fin M → polyHensel k r) (P : MvPolynomial (Fin r ⊕ Fin M) k) :
    evalPolyHensel y' (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) e) P) =
      evalPolyHensel (y' ∘ e) P := by
  change ((evalPolyHensel y').comp
    (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) e)).toRingHom) P = _
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro t
    cases t with
    | inl i => simp
    | inr j => simp

end Helpers

/-! ### 2. Inductive Step for Regular Square Systems -/

section SquareStep

private theorem square_step_unit {k : Type u} [Field k] {r h M : ℕ}
    (hh : h ≤ M) (g : Fin h → MvPolynomial (Fin (r + 1) ⊕ Fin M) k)
    (y : Fin M → MvPowerSeries (Fin (r + 1)) k)
    (hg : ∀ i, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) (g i) = 0)
    (hδ_unit : IsUnit (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y)
      (Matrix.det (Matrix.of fun (i j : Fin h) ↦
        MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g i)))))
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀) :
    ∃ y' : Fin M → polyHensel k (r + 1),
      (∀ i, evalPolyHensel y' (g i) = 0) ∧
      (∀ j, polyHenselToPowerSeries (r + 1) (y' j) - y j ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ N₀) := by
  let P_succ := MvPowerSeries (Fin (r + 1)) k
  let A := polyHensel k (r + 1)
  let δ := Matrix.det (Matrix.of fun (i j : Fin h) ↦
    MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g i))
  let z : Fin M → A := fun j ↦
    algebraMap (MvPolynomial (Fin (r + 1)) k) A (MvPowerSeries.truncTotal N₀ (y j))
  have hz_cong : ∀ j, polyHenselToPowerSeries (r + 1) (z j) - y j ∈
      IsLocalRing.maximalIdeal P_succ ^ N₀ := by
    intro j
    rw [mem_pow_maximalIdeal_mvPowerSeries_iff]
    intro d hd
    dsimp only [z, A]
    rw [map_sub, polyHenselToPowerSeries_algebraMap, MvPolynomial.coeff_coe,
      MvPowerSeries.coeff_truncTotal _ hd, sub_self]
  have hz_eval_cong : ∀ P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k,
      polyHenselToPowerSeries (r + 1) (evalPolyHensel z P) -
        MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) P ∈
          IsLocalRing.maximalIdeal P_succ ^ N₀ := by
    intro P
    rw [polyHenselToPowerSeries_evalPolyHensel]
    refine aeval_sub_aeval_mem_ideal (fun t ↦ ?_) P
    cases t with
    | inl i => simp
    | inr j => exact hz_cong j
  have hfg : ∀ i, MvPolynomial.eval (z ∘ Fin.castLE hh) (fixFreeVars h z (g i)) ∈
      IsLocalRing.maximalIdeal A ^ N₀ := by
    intro i
    rw [eval_fixFreeVars, spliceVec_self, mem_pow_maximalIdeal_polyHensel_iff]
    have hgi := hz_eval_cong (g i)
    rwa [hg i, sub_zero] at hgi
  have hδ_z_unit : IsUnit (TauCeti.jacobiMatrixAt (fun i ↦ fixFreeVars h z (g i))
      (z ∘ Fin.castLE hh)).det := by
    rw [det_jacobiMatrixAt_fixFreeVars, isUnit_polyHensel_iff]
    refine isUnit_of_sub_mem_maximalIdeal hδ_unit ?_
    exact Ideal.pow_le_self (by omega) (hz_eval_cong δ)
  have hJ : IsLocalRing.maximalIdeal A ^ N₀ ≤ IsLocalRing.maximalIdeal A :=
    Ideal.pow_le_self (by omega)
  obtain ⟨a, ⟨ha_zero, ha_cong⟩, _⟩ :=
    (TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_le
      hJ hfg hδ_z_unit).2
  refine ⟨spliceVec a z, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← eval_fixFreeVars z a]
    exact ha_zero i
  · have hdiff : spliceVec a z j - z j ∈ IsLocalRing.maximalIdeal A ^ N₀ := by
      dsimp only [spliceVec]
      split_ifs with hj
      · exact ha_cong ⟨j.val, hj⟩
      · simp
    have hdiff_ps : polyHenselToPowerSeries (r + 1) (spliceVec a z j) -
        polyHenselToPowerSeries (r + 1) (z j) ∈ IsLocalRing.maximalIdeal P_succ ^ N₀ := by
      rw [← map_sub]
      exact (mem_pow_maximalIdeal_polyHensel_iff N₀ _).mp hdiff
    have heq : polyHenselToPowerSeries (r + 1) (spliceVec a z j) - y j =
        (polyHenselToPowerSeries (r + 1) (spliceVec a z j) -
          polyHenselToPowerSeries (r + 1) (z j)) +
        (polyHenselToPowerSeries (r + 1) (z j) - y j) := by ring
    rw [heq]
    exact Ideal.add_mem _ hdiff_ps (hz_cong j)

private theorem square_step_regular {k : Type u} [Field k] {r h M : ℕ}
    (ih : ∀ {M' K' : ℕ} (Q' : Fin K' → MvPolynomial (Fin r ⊕ Fin M') k)
      (y' : Fin M' → MvPowerSeries (Fin r) k),
      (∀ ℓ, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y') (Q' ℓ) = 0) →
      ∀ N' : ℕ, ∃ z' : Fin M' → polyHensel k r,
        (∀ ℓ, evalPolyHensel z' (Q' ℓ) = 0) ∧
        (∀ j, polyHenselToPowerSeries r (z' j) - y' j ∈
          IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ N'))
    (hh : h ≤ M) (g : Fin h → MvPolynomial (Fin (r + 1) ⊕ Fin M) k)
    (y : Fin M → MvPowerSeries (Fin (r + 1)) k)
    (hg : ∀ i, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) (g i) = 0)
    (hreg : (MvPowerSeries.finSuccEquiv k r (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y)
      (Matrix.det (Matrix.of fun (i j : Fin h) ↦
        MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g i))))).map
      (IsLocalRing.residue (MvPowerSeries (Fin r) k)) ≠ 0)
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀) :
    ∃ y' : Fin M → polyHensel k (r + 1),
      (∀ i, evalPolyHensel y' (g i) = 0) ∧
      (∀ j, polyHenselToPowerSeries (r + 1) (y' j) - y j ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ N₀) := by
  let P_r := MvPowerSeries (Fin r) k
  let P_succ := MvPowerSeries (Fin (r + 1)) k
  let 𝔪_r := IsLocalRing.maximalIdeal P_r
  let 𝔪_succ := IsLocalRing.maximalIdeal P_succ
  let A_r := polyHensel k r
  let A := polyHensel k (r + 1)
  have : IsAdicComplete 𝔪_r P_r := isAdicComplete_maximalIdeal_mvPowerSeries r
  let δ := Matrix.det (Matrix.of fun (i j : Fin h) ↦
    MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g i))
  let f_δ : PowerSeries P_r :=
    MvPowerSeries.finSuccEquiv k r (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) δ)
  obtain ⟨w_hat, u_hat, hw_fact⟩ := PowerSeries.exists_isWeierstrassFactorization hreg
  have hw_dist : w_hat.IsDistinguishedAt 𝔪_r := hw_fact.isDistinguishedAt
  have hu_unit : IsUnit u_hat := hw_fact.isUnit
  have hf_eq : f_δ = (w_hat : PowerSeries P_r) * u_hat := hw_fact.eq_mul
  set d := w_hat.natDegree
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hw1 : w_hat = 1 := Polynomial.eq_one_of_monic_natDegree_zero hw_dist.monic hd0
    have hf_unit : IsUnit f_δ := by
      rw [hf_eq, hw1, Polynomial.coe_one, one_mul]
      exact hu_unit
    have hδ_unit : IsUnit (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) δ) := by
      have hsymm := hf_unit.map (MvPowerSeries.finSuccEquiv k r).symm.toRingHom
      simpa [f_δ] using hsymm
    exact square_step_unit hh g y hg hδ_unit N₀ hN₀
  -- Main case: `d ≥ 1`. Weierstrass-divide `y` by `w_hat ^ (N₀ + 2)`.
  set L := N₀ + 2
  have hwL_dist : (w_hat ^ L).IsDistinguishedAt 𝔪_r := isDistinguishedAt_pow hw_dist L
  have h1_notMem : PowerSeries.constantCoeff (1 : PowerSeries P_r) ∉ 𝔪_r := by
    rw [map_one]
    exact Ideal.IsMaximal.ne_top inferInstance ∘ (Ideal.eq_top_iff_one _).mpr
  have hwL_ne : ((w_hat ^ L : Polynomial P_r) : PowerSeries P_r).map
      (IsLocalRing.residue P_r) ≠ 0 :=
    hwL_dist.map_ne_zero_of_eq_mul _ 1 h1_notMem (mul_one _).symm
  have hwL_ord : (((w_hat ^ L : Polynomial P_r) : PowerSeries P_r).map
      (Ideal.Quotient.mk 𝔪_r)).order.toNat = d * L := by
    have hord := hwL_dist.coe_natDegree_eq_order_map _ 1 h1_notMem (mul_one _).symm
    change ((PowerSeries.map (Ideal.Quotient.mk 𝔪_r)) ↑(w_hat ^ L)).order.toNat = d * L
    rw [← hord, ENat.toNat_natCast, hw_dist.monic.natDegree_pow, mul_comm]
  have hdiv_all : ∀ j : Fin M, ∃ q : PowerSeries P_r, ∃ r_p : Polynomial P_r,
      (MvPowerSeries.finSuccEquiv k r (y j)).IsWeierstrassDivision
        ((w_hat ^ L : Polynomial P_r) : PowerSeries P_r) q r_p :=
    fun j ↦ PowerSeries.exists_isWeierstrassDivision
      (MvPowerSeries.finSuccEquiv k r (y j)) hwL_ne
  choose q_y r_hat hdiv using hdiv_all
  have hr_deg : ∀ j, (r_hat j).degree < (d * L : ℕ) := by
    intro j
    have hlt := (hdiv j).degree_lt
    rwa [hwL_ord] at hlt
  have hr_sub : ∀ j, (r_hat j : PowerSeries P_r) - MvPowerSeries.finSuccEquiv k r (y j) ∈
      Ideal.span {((w_hat ^ L : Polynomial P_r) : PowerSeries P_r)} := by
    intro j
    have heq : (r_hat j : PowerSeries P_r) - MvPowerSeries.finSuccEquiv k r (y j) =
        ((w_hat ^ L : Polynomial P_r) : PowerSeries P_r) * (-q_y j) := by
      rw [(hdiv j).eq_mul_add]; ring
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  -- Express `evalInPoly ... r_hat (g i) = w_hat ^ L * Q_hat i` and
  -- `evalInPoly ... r_hat δ = w_hat * U_hat`.
  have hQ_ex : ∀ i : Fin h, ∃ Q_p : Polynomial P_r,
      evalInPoly (MvPowerSeries.C : k →+* P_r) MvPowerSeries.X r_hat (g i) =
        w_hat ^ L * Q_p := by
    intro i
    have hmem := coe_evalInPoly_sub_finSuccEquiv_mem r_hat y hr_sub (g i)
    rw [hg i, map_zero, sub_zero, Ideal.mem_span_singleton] at hmem
    obtain ⟨q_ps, hq_ps⟩ := hmem
    obtain ⟨Q_p, hQp, _⟩ := weierstrass_poly_div_unique hw_dist L _ q_ps hq_ps
    exact ⟨Q_p, hQp⟩
  choose Q_hat hQ_hat using hQ_ex
  have hδ_mem : ((evalInPoly (MvPowerSeries.C : k →+* P_r) MvPowerSeries.X r_hat δ :
      Polynomial P_r) : PowerSeries P_r) - f_δ ∈
      Ideal.span {((w_hat ^ L : Polynomial P_r) : PowerSeries P_r)} :=
    coe_evalInPoly_sub_finSuccEquiv_mem r_hat y hr_sub δ
  rw [Ideal.mem_span_singleton] at hδ_mem
  obtain ⟨q_δ, hq_δ⟩ := hδ_mem
  have hδ_dvd : ((evalInPoly (MvPowerSeries.C : k →+* P_r) MvPowerSeries.X r_hat δ :
      Polynomial P_r) : PowerSeries P_r) =
      ((w_hat ^ 1 : Polynomial P_r) : PowerSeries P_r) *
        (u_hat + ((w_hat ^ (N₀ + 1) : Polynomial P_r) : PowerSeries P_r) * q_δ) := by
    have hL1 : L = 1 + (N₀ + 1) := by omega
    have hsub := eq_add_of_sub_eq hq_δ
    rw [hsub, hf_eq, hL1, pow_add, Polynomial.coe_mul, pow_one]
    ring
  obtain ⟨U_hat, hU_hat_eq, hU_hat_ps⟩ := weierstrass_poly_div_unique hw_dist 1 _ _ hδ_dvd
  rw [pow_one] at hU_hat_eq
  have hU_hat_unit : IsUnit (U_hat.coeff 0) := by
    have hc : U_hat.coeff 0 = PowerSeries.constantCoeff u_hat +
        (w_hat.coeff 0) ^ (N₀ + 1) * PowerSeries.constantCoeff q_δ := by
      have h0 := congrArg PowerSeries.constantCoeff hU_hat_ps
      simpa [map_add, map_mul, map_pow] using h0
    refine isUnit_of_sub_mem_maximalIdeal (PowerSeries.isUnit_iff_constantCoeff.mp hu_unit) ?_
    rw [hc, add_sub_cancel_left]
    have hw0 : w_hat.coeff 0 ∈ 𝔪_r := hw_dist.1.1 hd_pos
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hw0 (N₀ + 1)))
  -- Pack coefficients of `w_hat`, `r_hat`, `Q_hat`, `U_hat` into `Fin M_big`.
  let D_Q : ℕ := max (U_hat.natDegree + 1) ((Finset.univ.sup fun i ↦ (Q_hat i).natDegree) + 1)
  have hD_Q_U : U_hat.natDegree < D_Q := by omega
  have hD_Q_pos : 0 < D_Q := by omega
  have hD_Q_Q : ∀ i, (Q_hat i).natDegree < D_Q := fun i ↦ by
    have hle : (Q_hat i).natDegree ≤ Finset.univ.sup fun i ↦ (Q_hat i).natDegree :=
      Finset.le_sup (f := fun i ↦ (Q_hat i).natDegree) (Finset.mem_univ i)
    omega
  let Var := Fin d ⊕ (Fin M × Fin (d * L)) ⊕ (Fin h × Fin D_Q) ⊕ Fin D_Q
  let M_big := Fintype.card Var
  let eVar : Var ≃ Fin M_big := Fintype.equivFin Var
  let R_univ := MvPolynomial (Fin r ⊕ Fin M_big) k
  let varX : Var → R_univ := fun v ↦ MvPolynomial.X (Sum.inr (eVar v))
  let w_univ : Polynomial R_univ :=
    Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (varX (Sum.inl t)) * Polynomial.X ^ t.val
  let r_univ : Fin M → Polynomial R_univ := fun j ↦
    ∑ t : Fin (d * L), Polynomial.C (varX (Sum.inr (Sum.inl (j, t)))) * Polynomial.X ^ t.val
  let Q_univ : Fin h → Polynomial R_univ := fun i ↦
    ∑ t : Fin D_Q, Polynomial.C (varX (Sum.inr (Sum.inr (Sum.inl (i, t))))) * Polynomial.X ^ t.val
  let U_univ : Polynomial R_univ :=
    ∑ t : Fin D_Q, Polynomial.C (varX (Sum.inr (Sum.inr (Sum.inr t)))) * Polynomial.X ^ t.val
  let evalU := evalInPoly (MvPolynomial.C : k →+* R_univ)
    (fun s ↦ MvPolynomial.X (Sum.inl s)) r_univ
  let E_g : Fin h → Polynomial R_univ := fun i ↦ evalU (g i) - w_univ ^ L * Q_univ i
  let E_δ : Polynomial R_univ := evalU δ - w_univ * U_univ
  let D_eq : ℕ := max (E_δ.natDegree + 1) ((Finset.univ.sup fun i ↦ (E_g i).natDegree) + 1)
  have hD_eq_δ : E_δ.natDegree < D_eq := by omega
  have hD_eq_g : ∀ i, (E_g i).natDegree < D_eq := fun i ↦ by
    have hle : (E_g i).natDegree ≤ Finset.univ.sup fun i ↦ (E_g i).natDegree :=
      Finset.le_sup (f := fun i ↦ (E_g i).natDegree) (Finset.mem_univ i)
    omega
  let EqIdx := (Fin h × Fin D_eq) ⊕ Fin D_eq
  let K_big := Fintype.card EqIdx
  let eEq : EqIdx ≃ Fin K_big := Fintype.equivFin EqIdx
  let Q_big : Fin K_big → R_univ := fun ℓ ↦
    match eEq.symm ℓ with
    | Sum.inl (i, t) => (E_g i).coeff t.val
    | Sum.inr t => E_δ.coeff t.val
  let y_big : Fin M_big → P_r := fun v ↦
    match eVar.symm v with
    | Sum.inl t => w_hat.coeff t.val
    | Sum.inr (Sum.inl (j, t)) => (r_hat j).coeff t.val
    | Sum.inr (Sum.inr (Sum.inl (i, t))) => (Q_hat i).coeff t.val
    | Sum.inr (Sum.inr (Sum.inr t)) => U_hat.coeff t.val
  let ψ_hat : R_univ →+* P_r :=
    (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_big)).toRingHom
  have hψ_varX : ∀ v : Var, ψ_hat (varX v) = y_big (eVar v) := fun v ↦ by
    change MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_big)
      (MvPolynomial.X (Sum.inr (eVar v))) = y_big (eVar v)
    rw [MvPolynomial.aeval_X]
    rfl
  have hw_map_hat : w_univ.map ψ_hat = w_hat := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
    simp only [w_univ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, coeff_fin_sum_C_mul_X_pow]
    by_cases hlt : n < d
    · have hne : n ≠ d := by omega
      simp [hne, hlt, hψ_varX, y_big]
    · by_cases heq : n = d
      · subst heq
        simp only [ite_true, hlt, dite_false, add_zero]
        exact hw_dist.monic.coeff_natDegree.symm
      · have hgt : w_hat.natDegree < n := by omega
        simp [heq, hlt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hr_map_hat : ∀ j, (r_univ j).map ψ_hat = r_hat j := by
    intro j
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
    simp only [r_univ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, coeff_fin_sum_C_mul_X_pow]
    by_cases hlt : n < d * L
    · simp [hlt, hψ_varX, y_big]
    · rw [dite_eq_right hlt]
      have hdeg : (r_hat j).degree < (n : WithBot ℕ) :=
        lt_of_lt_of_le (hr_deg j) (WithBot.coe_le_coe.mpr (show d * L ≤ n by omega))
      exact (Polynomial.coeff_eq_zero_of_degree_lt hdeg).symm
  have hQ_map_hat : ∀ i, (Q_univ i).map ψ_hat = Q_hat i := by
    intro i
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
    simp only [Q_univ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, coeff_fin_sum_C_mul_X_pow]
    by_cases hlt : n < D_Q
    · simp [hlt, hψ_varX, y_big]
    · rw [dite_eq_right hlt]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (hD_Q_Q i) (show D_Q ≤ n by omega))).symm
  have hU_map_hat : U_univ.map ψ_hat = U_hat := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
    simp only [U_univ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, coeff_fin_sum_C_mul_X_pow]
    by_cases hlt : n < D_Q
    · simp [hlt, hψ_varX, y_big]
    · rw [dite_eq_right hlt]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le hD_Q_U (show D_Q ≤ n by omega))).symm
  have hψ_evalU : ∀ P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k,
      (evalU P).map ψ_hat =
        evalInPoly (MvPowerSeries.C : k →+* P_r) MvPowerSeries.X r_hat P := by
    intro P
    rw [map_evalInPoly]
    have hφ : ψ_hat.comp (MvPolynomial.C : k →+* R_univ) = (MvPowerSeries.C : k →+* P_r) := by
      apply RingHom.ext; intro c
      change MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_big)
        (MvPolynomial.C c) = MvPowerSeries.C c
      rw [MvPolynomial.aeval_C]
      rfl
    have hx : (ψ_hat ∘ fun s ↦ (MvPolynomial.X (Sum.inl s) : R_univ)) = MvPowerSeries.X := by
      funext s
      change MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_big)
        (MvPolynomial.X (Sum.inl s)) = MvPowerSeries.X s
      rw [MvPolynomial.aeval_X]
      rfl
    have hr_eq : (fun j ↦ (r_univ j).map ψ_hat) = r_hat := funext hr_map_hat
    rw [hφ, hx, hr_eq]
  have hQ_big_zero :
      ∀ ℓ, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_big) (Q_big ℓ) = 0 := by
    intro ℓ
    change ψ_hat (Q_big ℓ) = 0
    dsimp only [Q_big]
    cases hidx : eEq.symm ℓ with
    | inl p =>
      rcases p with ⟨i, t⟩
      rw [← Polynomial.coeff_map]
      have hEg0 : (E_g i).map ψ_hat = 0 := by
        simp only [E_g, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          hψ_evalU, hw_map_hat, hQ_map_hat, hQ_hat i, sub_self]
      rw [hEg0, Polynomial.coeff_zero]
    | inr t =>
      rw [← Polynomial.coeff_map]
      have hEδ0 : E_δ.map ψ_hat = 0 := by
        simp only [E_δ, Polynomial.map_sub, Polynomial.map_mul, hψ_evalU, hw_map_hat,
          hU_map_hat, hU_hat_eq, sub_self]
      rw [hEδ0, Polynomial.coeff_zero]
  -- Apply the induction hypothesis for `r` variables at precision `N₀`.
  obtain ⟨y_big', hy_big'_zero, hy_big'_cong⟩ := ih Q_big y_big hQ_big_zero N₀
  let ψ_bar : R_univ →+* A_r := evalPolyHensel y_big'
  let w_bar : Polynomial A_r := w_univ.map ψ_bar
  let r_bar : Fin M → Polynomial A_r := fun j ↦ (r_univ j).map ψ_bar
  let Q_bar : Fin h → Polynomial A_r := fun i ↦ (Q_univ i).map ψ_bar
  let U_bar : Polynomial A_r := U_univ.map ψ_bar
  have hψ_bar_varX : ∀ v : Var, ψ_bar (varX v) = y_big' (eVar v) := fun v ↦ by
    dsimp only [ψ_bar, varX, A_r]
    exact evalPolyHensel_X_inr y_big' (eVar v)
  have hψ_bar_evalU : ∀ P : MvPolynomial (Fin (r + 1) ⊕ Fin M) k,
      (evalU P).map ψ_bar =
        evalInPoly
          ((algebraMap (MvPolynomial (Fin r) k) A_r).comp MvPolynomial.C)
          (fun s ↦ algebraMap (MvPolynomial (Fin r) k) A_r (MvPolynomial.X s))
          r_bar P := by
    intro P
    rw [map_evalInPoly]
    have hφ : ψ_bar.comp (MvPolynomial.C : k →+* R_univ) =
        (algebraMap (MvPolynomial (Fin r) k) A_r).comp MvPolynomial.C := by
      apply RingHom.ext; intro c
      dsimp only [ψ_bar, A_r, RingHom.comp_apply]
      exact evalPolyHensel_C y_big' c
    have hx : (ψ_bar ∘ fun s ↦ (MvPolynomial.X (Sum.inl s) : R_univ)) =
        (fun s ↦ algebraMap (MvPolynomial (Fin r) k) A_r (MvPolynomial.X s)) := by
      funext s
      dsimp only [ψ_bar, A_r, Function.comp_apply]
      exact evalPolyHensel_X_inl y_big' s
    rw [hφ, hx]
  have hEg_bar : ∀ i, evalInPoly
      ((algebraMap (MvPolynomial (Fin r) k) A_r).comp MvPolynomial.C)
      (fun s ↦ algebraMap (MvPolynomial (Fin r) k) A_r (MvPolynomial.X s))
      r_bar (g i) = w_bar ^ L * Q_bar i := by
    intro i
    have h0 : (E_g i).map ψ_bar = 0 := by
      refine map_polynomial_eq_zero_of_coeff_lt ψ_bar (E_g i) (hD_eq_g i) fun n hn ↦ ?_
      have hq := hy_big'_zero (eEq (Sum.inl (i, ⟨n, hn⟩)))
      simpa [ψ_bar, Q_big] using hq
    simp only [E_g, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      hψ_bar_evalU] at h0
    exact sub_eq_zero.mp h0
  have hEδ_bar : evalInPoly
      ((algebraMap (MvPolynomial (Fin r) k) A_r).comp MvPolynomial.C)
      (fun s ↦ algebraMap (MvPolynomial (Fin r) k) A_r (MvPolynomial.X s))
      r_bar δ = w_bar * U_bar := by
    have h0 : E_δ.map ψ_bar = 0 := by
      refine map_polynomial_eq_zero_of_coeff_lt ψ_bar E_δ hD_eq_δ fun n hn ↦ ?_
      have hq := hy_big'_zero (eEq (Sum.inr ⟨n, hn⟩))
      simpa [ψ_bar, Q_big] using hq
    simp only [E_δ, Polynomial.map_sub, Polynomial.map_mul, hψ_bar_evalU] at h0
    exact sub_eq_zero.mp h0
  -- Check `w_bar` is monic of degree `d` and distinguished, and `U_bar.coeff 0` is a unit.
  have hw_bar_coeff : ∀ n, w_bar.coeff n =
      (if n = d then 1 else 0) +
        if hn : n < d then y_big' (eVar (Sum.inl ⟨n, hn⟩)) else 0 := by
    intro n
    simp only [w_bar, w_univ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, coeff_fin_sum_C_mul_X_pow, hψ_bar_varX]
  have hw_bar_natDeg : w_bar.natDegree = d := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [hw_bar_coeff]
      have hne : n ≠ d := by omega
      have hnot : ¬ n < d := by omega
      simp [hne, hnot]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hw_bar_coeff]
      simp
  have hw_bar_monic : w_bar.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hw_bar_natDeg, hw_bar_coeff]
    simp
  have hw_bar_dist : ∀ i < w_bar.natDegree, w_bar.coeff i ∈ IsLocalRing.maximalIdeal A_r := by
    intro i hi
    rw [hw_bar_natDeg] at hi
    rw [hw_bar_coeff, ite_eq_right (by omega), zero_add, dite_eq_left hi]
    have hmem1 :
        polyHenselToPowerSeries r (y_big' (eVar (Sum.inl ⟨i, hi⟩))) ∈ 𝔪_r ^ 1 := by
      rw [pow_one]
      have hcong := Ideal.pow_le_self (by omega : N₀ ≠ 0)
        (hy_big'_cong (eVar (Sum.inl ⟨i, hi⟩)))
      have hy_eq : y_big (eVar (Sum.inl ⟨i, hi⟩)) = w_hat.coeff i := by simp [y_big]
      rw [hy_eq] at hcong
      have heq : polyHenselToPowerSeries r (y_big' (eVar (Sum.inl ⟨i, hi⟩))) =
          (polyHenselToPowerSeries r (y_big' (eVar (Sum.inl ⟨i, hi⟩))) - w_hat.coeff i) +
            w_hat.coeff i := by ring
      rw [heq]
      exact Ideal.add_mem _ hcong (hw_dist.1.1 hi)
    have hmemA := (mem_pow_maximalIdeal_polyHensel_iff 1 _).mpr hmem1
    rwa [pow_one] at hmemA
  have hU_bar_unit : IsUnit (U_bar.coeff 0) := by
    rw [isUnit_polyHensel_iff]
    have h0 : U_bar.coeff 0 = y_big' (eVar (Sum.inr (Sum.inr (Sum.inr ⟨0, hD_Q_pos⟩)))) := by
      simp only [U_bar, U_univ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, coeff_fin_sum_C_mul_X_pow, dite_eq_left hD_Q_pos,
        hψ_bar_varX]
    rw [h0]
    have hcong := Ideal.pow_le_self (by omega : N₀ ≠ 0)
      (hy_big'_cong (eVar (Sum.inr (Sum.inr (Sum.inr ⟨0, hD_Q_pos⟩)))))
    have hy_eq : y_big (eVar (Sum.inr (Sum.inr (Sum.inr ⟨0, hD_Q_pos⟩)))) = U_hat.coeff 0 := by
      simp [y_big]
    rw [hy_eq] at hcong
    exact isUnit_of_sub_mem_maximalIdeal hU_hat_unit hcong
  -- Lift `r_bar`, `w_bar`, `U_bar` to `polyHensel k (r + 1)` and apply Cramer–Bourbaki Hensel.
  let y₀ : Fin M → A := fun j ↦ polyHenselSuccLift r (r_bar j)
  let w_A : A := polyHenselSuccLift r w_bar
  let U_A : A := polyHenselSuccLift r U_bar
  have hw_A_mem : w_A ∈ IsLocalRing.maximalIdeal A :=
    polyHenselSuccLift_mem_maximalIdeal_of_distinguished (by omega) hw_bar_dist
  have hw_A_ne : w_A ≠ 0 := polyHenselSuccLift_ne_zero_of_monic hw_bar_monic
  have hU_A_unit : IsUnit U_A := (isUnit_polyHenselSuccLift_iff U_bar).mpr hU_bar_unit
  have hΔ_eq : (TauCeti.jacobiMatrixAt (fun i ↦ fixFreeVars h y₀ (g i))
      (y₀ ∘ Fin.castLE hh)).det = w_A * U_A := by
    rw [det_jacobiMatrixAt_fixFreeVars, ← polyHenselSuccLift_evalInPoly r_bar δ, hEδ_bar,
      map_mul]
  have hΔ_nzd : (TauCeti.jacobiMatrixAt (fun i ↦ fixFreeVars h y₀ (g i))
      (y₀ ∘ Fin.castLE hh)).det ∈ nonZeroDivisors A := by
    rw [hΔ_eq]
    exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hw_A_ne hU_A_unit.ne_zero)
  have hfg : ∀ i, MvPolynomial.eval (y₀ ∘ Fin.castLE hh) (fixFreeVars h y₀ (g i)) ∈
      Ideal.span {(TauCeti.jacobiMatrixAt (fun i ↦ fixFreeVars h y₀ (g i))
        (y₀ ∘ Fin.castLE hh)).det ^ 2} * IsLocalRing.maximalIdeal A ^ N₀ := by
    intro i
    rw [eval_fixFreeVars, spliceVec_self, ← polyHenselSuccLift_evalInPoly r_bar (g i),
      hEg_bar i, map_mul, map_pow, hΔ_eq]
    obtain ⟨u, hu⟩ := hU_A_unit
    have hw_eq : w_A = (w_A * U_A) * (u⁻¹ : Aˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    have hpow : w_A ^ L * polyHenselSuccLift r (Q_bar i) =
        ((w_A * U_A) ^ 2) * (((u⁻¹ : Aˣ) : A) ^ 2 * w_A ^ N₀ *
          polyHenselSuccLift r (Q_bar i)) := by
      have hL2 : L = 2 + N₀ := by omega
      rw [hL2, pow_add]
      nth_rw 1 [hw_eq]
      rw [mul_pow]
      ring
    rw [hpow]
    refine Ideal.mul_mem_mul (Ideal.subset_span rfl) ?_
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
    exact Ideal.pow_mem_pow hw_A_mem N₀
  have hJ : IsLocalRing.maximalIdeal A ^ N₀ ≤ IsLocalRing.maximalIdeal A :=
    Ideal.pow_le_self (by omega)
  obtain ⟨a, ⟨ha_zero, ha_cong⟩, _⟩ :=
    (TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_det_nonZeroDivisors_of_le
      hJ hΔ_nzd hfg).2
  refine ⟨spliceVec a y₀, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← eval_fixFreeVars y₀ a]
    exact ha_zero i
  · -- Piece A: `spliceVec a y₀ j - y₀ j ∈ 𝔪_A ^ N₀`.
    have hA_mem : polyHenselToPowerSeries (r + 1) (spliceVec a y₀ j) -
        polyHenselToPowerSeries (r + 1) (y₀ j) ∈ 𝔪_succ ^ N₀ := by
      rw [← map_sub, ← mem_pow_maximalIdeal_polyHensel_iff]
      dsimp only [spliceVec]
      split_ifs with hj
      · exact Ideal.mul_le_right (ha_cong ⟨j.val, hj⟩)
      · simp
    -- Piece B: `polyHenselToPowerSeries (r + 1) (y₀ j)` agrees with `finSuccEquiv.symm (r_hat j)`
    -- modulo `𝔪_succ ^ N₀`.
    have hB_mem : polyHenselToPowerSeries (r + 1) (y₀ j) -
        (MvPowerSeries.finSuccEquiv k r).symm ((r_hat j : Polynomial P_r) : PowerSeries P_r) ∈
        𝔪_succ ^ N₀ := by
      simp only [y₀, polyHenselToPowerSeries_succLift, ← map_sub]
      refine finSuccEquiv_symm_mem_pow_of_coeff_mem_pow fun n ↦ ?_
      rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
      simp only [r_bar, r_univ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, coeff_fin_sum_C_mul_X_pow, hψ_bar_varX]
      by_cases hlt : n < d * L
      · rw [dite_eq_left hlt]
        have hcong := hy_big'_cong (eVar (Sum.inr (Sum.inl (j, ⟨n, hlt⟩))))
        have hy_eq : y_big (eVar (Sum.inr (Sum.inl (j, ⟨n, hlt⟩)))) = (r_hat j).coeff n := by
          simp [y_big]
        rwa [hy_eq] at hcong
      · rw [dite_eq_right hlt, map_zero, zero_sub, neg_mem_iff]
        have hdeg : (r_hat j).degree < (n : WithBot ℕ) :=
          lt_of_lt_of_le (hr_deg j) (WithBot.coe_le_coe.mpr (show d * L ≤ n by omega))
        rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg]
        exact zero_mem _
    -- Piece C: `finSuccEquiv.symm (r_hat j) - y j ∈ 𝔪_succ ^ N₀`.
    have hC_mem : (MvPowerSeries.finSuccEquiv k r).symm
        ((r_hat j : Polynomial P_r) : PowerSeries P_r) - y j ∈ 𝔪_succ ^ N₀ := by
      have hsub_ps : ((r_hat j : Polynomial P_r) : PowerSeries P_r) -
          MvPowerSeries.finSuccEquiv k r (y j) =
          -(((w_hat : PowerSeries P_r) ^ L) * q_y j) := by
        rw [(hdiv j).eq_mul_add, Polynomial.coe_pow]
        ring
      have hC_eq : (MvPowerSeries.finSuccEquiv k r).symm
          ((r_hat j : Polynomial P_r) : PowerSeries P_r) - y j =
          -(((MvPowerSeries.finSuccEquiv k r).symm (w_hat : PowerSeries P_r)) ^ L *
            (MvPowerSeries.finSuccEquiv k r).symm (q_y j)) := by
        apply (MvPowerSeries.finSuccEquiv k r).injective
        simp only [map_sub, map_neg, map_mul, map_pow, AlgEquiv.apply_symm_apply]
        exact hsub_ps
      rw [hC_eq, neg_mem_iff]
      have hw_ps_mem :
          (MvPowerSeries.finSuccEquiv k r).symm (w_hat : PowerSeries P_r) ∈ 𝔪_succ := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
          isUnit_iff_ne_zero, not_not, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hc := MvPowerSeries.coeff_coeff_finSuccEquiv
          ((MvPowerSeries.finSuccEquiv k r).symm (w_hat : PowerSeries P_r)) (k := 0) (x := 0)
        rw [AlgEquiv.apply_symm_apply, Finsupp.cons_zero_zero, Polynomial.coeff_coe] at hc
        rw [← hc, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hw0 := hw_dist.1.1 hd_pos
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
          isUnit_iff_ne_zero, not_not] at hw0
        exact hw0
      refine Ideal.mul_mem_right _ _ ?_
      exact Ideal.pow_le_pow_right (by omega : N₀ ≤ L) (Ideal.pow_mem_pow hw_ps_mem L)
    have htotal : polyHenselToPowerSeries (r + 1) (spliceVec a y₀ j) - y j =
        (polyHenselToPowerSeries (r + 1) (spliceVec a y₀ j) -
          polyHenselToPowerSeries (r + 1) (y₀ j)) +
        ((polyHenselToPowerSeries (r + 1) (y₀ j) -
          (MvPowerSeries.finSuccEquiv k r).symm ((r_hat j : Polynomial P_r) : PowerSeries P_r)) +
        ((MvPowerSeries.finSuccEquiv k r).symm
          ((r_hat j : Polynomial P_r) : PowerSeries P_r) - y j)) := by ring
    rw [htotal]
    exact Ideal.add_mem _ hA_mem (Ideal.add_mem _ hB_mem hC_mem)

end SquareStep

/-! ### 3. Polynomial Artin Approximation Theorem -/

/-- **Polynomial Artin approximation theorem over a field `k`**: given finitely many polynomials
`Q : Fin K → MvPolynomial (Fin r ⊕ Fin M) k`, a formal power series solution
`y : Fin M → MvPowerSeries (Fin r) k` satisfying `Q ℓ (X, y) = 0` for all `ℓ`, and any
approximation order `N : ℕ`, there exists a solution `y' : Fin M → polyHensel k r` in the
henselization of `k[X₀, …, X_{r-1}]` at `(X₀, …, X_{r-1})` satisfying
`evalPolyHensel y' (Q ℓ) = 0` for all `ℓ` and
`polyHenselToPowerSeries r (y' j) - y j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ N`
for every `j`. -/
theorem polynomial_artin_approximation {k : Type u} [Field k] {r M K : ℕ}
    (Q : Fin K → MvPolynomial (Fin r ⊕ Fin M) k)
    (y : Fin M → MvPowerSeries (Fin r) k)
    (hQ : ∀ ℓ, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) (Q ℓ) = 0)
    (N : ℕ) :
    ∃ y' : Fin M → polyHensel k r,
      (∀ ℓ, evalPolyHensel y' (Q ℓ) = 0) ∧
      (∀ j, polyHenselToPowerSeries r (y' j) - y j ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ N) := by
  induction r generalizing M K N with
  | zero =>
    let y' : Fin M → polyHensel k 0 := fun j ↦
      algebraMap (MvPolynomial (Fin 0) k) (polyHensel k 0)
        (MvPolynomial.C (MvPowerSeries.constantCoeff (y j)))
    have hy'_eq : ∀ j, polyHenselToPowerSeries 0 (y' j) = y j := by
      intro j
      ext d
      have hd0 : d = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
      subst hd0
      simp only [y', polyHenselToPowerSeries_algebraMap, MvPolynomial.coe_C,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C]
    refine ⟨y', fun ℓ ↦ ?_, fun j ↦ ?_⟩
    · apply polyHenselToPowerSeries_injective 0
      rw [polyHenselToPowerSeries_evalPolyHensel, map_zero]
      have hfun : polyHenselToPowerSeries 0 ∘ y' = y := funext hy'_eq
      rw [hfun]
      exact hQ ℓ
    · rw [hy'_eq j, sub_self]
      exact zero_mem _
  | succ r ih =>
    obtain ⟨h, hh, e, g, s, hg, hδ_ne, hs_ne, hsQ⟩ :=
      exists_triangular_jacobian_system Q y hQ
    let y_e : Fin M → MvPowerSeries (Fin (r + 1)) k := y ∘ e
    let Q_e : Fin K → MvPolynomial (Fin (r + 1) ⊕ Fin M) k :=
      fun ℓ ↦ MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) e.symm) (Q ℓ)
    let δ := Matrix.det (Matrix.of fun (i j : Fin h) ↦
      MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g i))
    -- Pick `N₀ ≥ max N 1` so that `s(X, y_e) ∉ 𝔪 ^ N₀`.
    have hs_coeff : ∃ d₀ : Fin (r + 1) →₀ ℕ,
        MvPowerSeries.coeff d₀ (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_e) s) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hs_ne (MvPowerSeries.ext hall)
    obtain ⟨d₀, hd₀_ne⟩ := hs_coeff
    let N₀ : ℕ := max (max N 1) (Finsupp.degree d₀ + 1)
    have hN₀_ge_N : N ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hN₀_ge_1 : 1 ≤ N₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    have hs_notMem : MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_e) s ∉
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ N₀ := by
      intro hmem
      have h0 := (mem_pow_maximalIdeal_mvPowerSeries_iff N₀ _).mp hmem d₀ (by omega)
      exact hd₀_ne h0
    -- Apply a Nagata coordinate change making `δ(X, y_e)` `X₀`-regular.
    obtain ⟨B, hB, hreg⟩ := exists_nagata_regular hδ_ne
    let g_B : Fin h → MvPolynomial (Fin (r + 1) ⊕ Fin M) k :=
      fun i ↦ nagataShiftPoly B (g i)
    let y_B : Fin M → MvPowerSeries (Fin (r + 1)) k := nagataPSEquiv B hB ∘ y_e
    have hg_B : ∀ i, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_B) (g_B i) = 0 := by
      intro i
      rw [← nagataPSEquiv_aeval B hB, hg i, map_zero]
    have hδ_B_eq : Matrix.det (Matrix.of fun (i j : Fin h) ↦
        MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g_B i)) =
        nagataShiftPoly B δ := by
      change _ = (nagataShiftPoly B).toRingHom δ
      rw [(nagataShiftPoly B).toRingHom.map_det]
      congr 1
      apply Matrix.ext
      intro i j
      exact pderiv_inr_nagataShiftPoly B (Fin.castLE hh j) (g i)
    have hreg_B : (MvPowerSeries.finSuccEquiv k r (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_B)
        (Matrix.det (Matrix.of fun (i j : Fin h) ↦
          MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g_B i))))).map
        (IsLocalRing.residue (MvPowerSeries (Fin r) k)) ≠ 0 := by
      rw [hδ_B_eq, ← nagataPSEquiv_aeval B hB]
      exact hreg
    obtain ⟨y_B', hy_B'_zero, hy_B'_cong⟩ :=
      square_step_regular (fun Q' y' hQ' N' ↦ ih Q' y' hQ' N')
        hh g_B y_B hg_B hreg_B N₀ hN₀_ge_1
    -- Pull back along `(nagataHenselEquiv B hB).symm`.
    let y_e' : Fin M → polyHensel k (r + 1) := fun j ↦ (nagataHenselEquiv B hB).symm (y_B' j)
    have hy_e'_g : ∀ i, evalPolyHensel y_e' (g i) = 0 := by
      intro i
      apply (nagataHenselEquiv B hB).injective
      rw [nagataHenselEquiv_evalPolyHensel B hB, map_zero]
      have hcomp : nagataHenselEquiv B hB ∘ y_e' = y_B' := by
        funext j; exact (nagataHenselEquiv B hB).apply_symm_apply (y_B' j)
      rw [hcomp]
      exact hy_B'_zero i
    have hy_e'_cong : ∀ j, polyHenselToPowerSeries (r + 1) (y_e' j) - y_e j ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ N₀ := by
      intro j
      rw [← nagataPSEquiv_mem_pow_maximalIdeal_iff B hB N₀, map_sub,
        ← polyHenselToPowerSeries_nagataHenselEquiv B hB]
      have happly : nagataHenselEquiv B hB (y_e' j) = y_B' j :=
        (nagataHenselEquiv B hB).apply_symm_apply (y_B' j)
      rw [happly]
      exact hy_B'_cong j
    have hs_eval_ne : evalPolyHensel y_e' s ≠ 0 := by
      intro h0
      have hdiff : polyHenselToPowerSeries (r + 1) (evalPolyHensel y_e' s) -
          MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_e) s ∈
            IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ N₀ := by
        rw [polyHenselToPowerSeries_evalPolyHensel]
        refine aeval_sub_aeval_mem_ideal (fun t ↦ ?_) s
        cases t with
        | inl i => simp
        | inr j => exact hy_e'_cong j
      rw [h0, map_zero, zero_sub, neg_mem_iff] at hdiff
      exact hs_notMem hdiff
    have hy_e'_Q : ∀ ℓ, evalPolyHensel y_e' (Q_e ℓ) = 0 := by
      intro ℓ
      have hspan_ker : Ideal.span (Set.range g) ≤ RingHom.ker (evalPolyHensel y_e') := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hy_e'_g i
      have hprod : evalPolyHensel y_e' s * evalPolyHensel y_e' (Q_e ℓ) = 0 := by
        rw [← map_mul]
        exact hspan_ker (hsQ ℓ)
      exact (mul_eq_zero.mp hprod).resolve_left hs_eval_ne
    -- Undo the permutation `e`.
    refine ⟨y_e' ∘ e.symm, fun ℓ ↦ ?_, fun j ↦ ?_⟩
    · rw [← evalPolyHensel_rename_inr e.symm y_e' (Q ℓ)]
      exact hy_e'_Q ℓ
    · have hmem := hy_e'_cong (e.symm j)
      have hy_eq : y_e (e.symm j) = y j := by simp [y_e]
      rw [hy_eq] at hmem
      exact Ideal.pow_le_pow_right hN₀_ge_N hmem

end TauCeti.Deformation
