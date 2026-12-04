module

public import PaperLib.RepresentationTheory.FusionQuiver.CartanLieAction
public import PaperLib.RepresentationTheory.FusionQuiver.HochschildCap
public import PaperLib.RepresentationTheory.FusionQuiver.HochschildGerstenhaber
public import PaperLib.RingTheory.CyclicCohomology.LieDerivative
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Tamarkin–Tsygan Cartan Calculus on Hochschild and Cyclic Homology

For a commutative ring `R` and associative unital `R`-algebra `A`, this module builds on the
chain- and homology-level Lie derivatives of
`PaperLib.RepresentationTheory.FusionQuiver.CartanLieAction`
and the cap contraction of `PaperLib.RepresentationTheory.FusionQuiver.HochschildCap` to
prove:

* the Tamarkin–Tsygan Cartan commutator identity `[L_D, ι_f] = ι_{[D̃, f]_G}` on chains
  (`chainLieDeriv_capContraction_sub`) and Hochschild homology (`homologyCap_lieDeriv_sub`),
  together with the degree-`0` identity `ι_{D̃} ∘ B_0 = L_D`;
* the inner contraction homotopy `chainInnerContraction z n : C_n(A) →ₗ[R] C_{n+1}(A)` showing
  that every inner derivation `ad_z` acts trivially on `HH_n(A)` and `HC_n(A)`;
* characteristic-free `R[X]` witnesses over any `[CommRing R] [Nontrivial R]` for `HH_0`,
  `HH_1` (via Kähler trace), `HC^{bic}_0`, `HC^-_1`, and `[L_{d/dX}, ι_X]([1]) = [1] ≠ 0`.

All declarations are proved under standard Lean axioms.
-/

public section
noncomputable section

open PaperLib.HochschildCohomology PiTensorProduct TauCeti
open scoped BigOperators DirectSum Polynomial

namespace Hochschild
universe u v

/-! ### 1. Tamarkin–Tsygan Cartan calculus and degree-`0` `ι_{D̃} ∘ B_0` -/

section CartanIdentity
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

private theorem koszulGerstenhaberBracket_derivation_apply {p : ℕ}
    (D : derivationLieAlgebra R A) (f : algebraHochschildCochains R A p) (b : Fin p → A) :
    algebraHochschildCast R A (by omega : 1 + p - 1 = p)
        (koszulGerstenhaberBracket (derivationCocyclesEquiv R A D).1 f) b =
      (D : Module.End R A) (f b) -
        ∑ i : Fin p, f (Function.update b i ((D : Module.End R A) (b i))) := by
  rw [algebraHochschildCast_apply, koszulGerstenhaberBracket_one_left,
    hochschildGerstenhaberBracket_def, sub_apply, hochschildCircle_def, sum_apply,
    Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul,
    hochschildBraceAt_apply, derivationCocyclesEquiv_apply_val]
  congr 1
  · rw [hochschildBraceTuple_apply_of_eq (0 : Fin 1) 0 rfl]
    congr 2; ext j
    rw [hochschildBraceSlice_apply]
    exact congrArg b (Fin.ext (by simp))
  · simp only [Nat.cast_one, sub_self, zero_mul, Int.negOnePow_zero, one_smul,
      algebraHochschildCast_apply]
    rw [hochschildCircle_def, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.cast_one, sub_self, mul_zero, Int.negOnePow_zero, one_smul,
      hochschildBraceAt_apply, derivationCocyclesEquiv_apply_val, hochschildBraceSlice_apply]
    congr 1; ext j
    rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | heq | hgt
    · rw [hochschildBraceTuple_apply_of_lt i j hlt,
        Function.update_of_ne (Fin.ne_of_val_ne (by omega))]
      exact congrArg b (Fin.ext (by simp))
    · have hji : j = i := Fin.ext heq
      subst hji
      rw [hochschildBraceTuple_apply_of_eq j j rfl, Function.update_self]
      congr 2
    · rw [hochschildBraceTuple_apply_of_gt i j hgt,
        Function.update_of_ne (Fin.ne_of_val_ne (by omega))]
      exact congrArg b (Fin.ext (by simp; omega))

private theorem sum_fin_split_cap {M : Type*} [AddCommGroup M] (p m : ℕ)
    (g : Fin (p + m + 1) → M) :
    ∑ j : Fin (p + m + 1), g j =
      g 0 + (∑ i : Fin p, g ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) +
        ∑ k : Fin m, g ⟨(k : ℕ) + p + 1, by have := k.isLt; omega⟩ := by
  rw [Fin.sum_univ_succ]
  let e : Fin p ⊕ Fin m ≃ Fin (p + m) := finSumFinEquiv
  have hrest : (∑ j : Fin (p + m), g j.succ) =
      (∑ i : Fin p, g ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) +
        ∑ k : Fin m, g ⟨(k : ℕ) + p + 1, by have := k.isLt; omega⟩ := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ congrArg g (Fin.ext (by simp [e]; omega))
  rw [hrest]
  exact (add_assoc _ _ _).symm

/-- Tamarkin–Tsygan Cartan commutator on chains:
`[L_D, ι_f](x) = L_D(ι_f x) - ι_f(L_D x) = ι_{[D̃, f]_G}(x)`. -/
theorem chainLieDeriv_capContraction_sub (D : derivationLieAlgebra R A) (p n : ℕ)
    (f : algebraHochschildCochains R A p) (x : hochschildChains R A n) :
    chainLieDeriv R A D (n - p) (capContraction R A p n f x) -
        capContraction R A p n f (chainLieDeriv R A D n x) =
      capContraction R A p n
        (algebraHochschildCast R A (by omega : 1 + p - 1 = p)
          (koszulGerstenhaberBracket (derivationCocyclesEquiv R A D).1 f)) x := by
  by_cases hpn : p ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpn
    clear hpn
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      have hr1 : chainLieDeriv R A D (p + m - p)
            (capContraction R A p (p + m) f (r • tprod R a)) -
          capContraction R A p (p + m) f (chainLieDeriv R A D (p + m) (r • tprod R a)) =
          r • (chainLieDeriv R A D (p + m - p) (capContraction R A p (p + m) f (tprod R a)) -
            capContraction R A p (p + m) f (chainLieDeriv R A D (p + m) (tprod R a))) := by
        simp only [map_smul, smul_sub]
      rw [hr1, map_smul]; congr 1
      have hsub : p + m - p = m := by omega
      let b : Fin p → A := fun i ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
      let cTuple : Fin (p + m - p + 1) → A :=
        Fin.cases (a 0 * f b)
          (fun k : Fin (p + m - p) ↦ a ⟨(k : ℕ) + p + 1, by have := k.isLt; omega⟩)
      have hcap0 : capContraction R A p (p + m) f (tprod R a) = tprod R cTuple :=
        capContraction_tprod R A (by omega : p ≤ p + m) f a
      have hL : chainLieDeriv R A D (p + m - p) (capContraction R A p (p + m) f (tprod R a)) =
          (tprod R (Function.update cTuple 0 ((D : Module.End R A) (a 0) * f b)) +
            tprod R (Function.update cTuple 0 (a 0 * (D : Module.End R A) (f b)))) +
            ∑ s : Fin (p + m - p), tprod R (Function.update cTuple s.succ
              ((D : Module.End R A) (a ⟨(s : ℕ) + p + 1, by have := s.isLt; omega⟩))) := by
        rw [hcap0, chainLieDeriv_tprod, Fin.sum_univ_succ]
        congr 1
        change tprod R (Function.update cTuple 0 ((D : Module.End R A) (a 0 * f b))) = _
        rw [derivationLieAlgebra.leibniz, (tprod R).map_update_add]
      have hR : capContraction R A p (p + m) f (chainLieDeriv R A D (p + m) (tprod R a)) =
          tprod R (Function.update cTuple 0 ((D : Module.End R A) (a 0) * f b)) +
            (∑ i : Fin p, tprod R (Function.update cTuple 0
              (a 0 * f (Function.update b i ((D : Module.End R A) (b i)))))) +
            ∑ s : Fin (p + m - p), tprod R (Function.update cTuple s.succ
              ((D : Module.End R A) (a ⟨(s : ℕ) + p + 1, by have := s.isLt; omega⟩))) := by
        rw [chainLieDeriv_tprod, map_sum, sum_fin_split_cap p m]
        congr 1
        · congr 1
          · rw [capContraction_tprod R A (by omega : p ≤ p + m)]
            congr 1; ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
            · simp only [Fin.cases_zero, Function.update_self]
              refine congrArg (_ * ·) (congrArg f (funext fun i ↦ ?_))
              rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
            · rw [Fin.cases_succ, Function.update_of_ne (Fin.succ_ne_zero k),
                Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; rfl
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [capContraction_tprod R A (by omega : p ≤ p + m)]
            congr 1; ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
            · simp only [Fin.cases_zero, Function.update_self]
              rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
              refine congrArg (_ * ·) (congrArg f (funext fun q ↦ ?_))
              by_cases hqi : q = i
              · subst hqi; rw [Function.update_self, Function.update_self]
              · have hne : (q : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hqi
                rw [Function.update_of_ne hqi,
                  Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
            · have hk := k.isLt; have hi := i.isLt
              rw [Fin.cases_succ, Function.update_of_ne (Fin.succ_ne_zero k),
                Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; rfl
        · let he : Fin m ≃ Fin (p + m - p) := finCongr hsub.symm
          rw [← Equiv.sum_comp he]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [capContraction_tprod R A (by omega : p ≤ p + m)]
          congr 1; ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
          · simp only [Fin.cases_zero]
            rw [Function.update_of_ne (Fin.succ_ne_zero _).symm,
              Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
            refine congrArg (_ * ·) (congrArg f (funext fun q ↦ ?_))
            have hq := q.isLt
            rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
          · rw [Fin.cases_succ]
            by_cases hks : k = he s
            · subst hks
              have hk_eq : (⟨((he s : Fin (p + m - p)) : ℕ) + p + 1, by
                  have := (he s).isLt; omega⟩ : Fin (p + m + 1)) =
                  ⟨(s : ℕ) + p + 1, by have := s.isLt; omega⟩ :=
                Fin.ext (by dsimp [he])
              rw [hk_eq, Function.update_self, Function.update_self]
            · have hne : (k : ℕ) ≠ (s : ℕ) :=
                fun h ↦ hks (Fin.ext (by dsimp [he]; exact h))
              rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
                Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [he]; omega))]
              rfl
      rw [hL, hR]
      have hdiff :
          ((tprod R (Function.update cTuple 0 (a 0 * (D : Module.End R A) (f b)))) -
            ∑ i : Fin p, tprod R (Function.update cTuple 0
              (a 0 * f (Function.update b i ((D : Module.End R A) (b i)))))) =
          capContraction R A p (p + m)
            (algebraHochschildCast R A (by omega : 1 + p - 1 = p)
              (koszulGerstenhaberBracket (derivationCocyclesEquiv R A D).1 f))
            (tprod R a) := by
        rw [capContraction_tprod R A (by omega : p ≤ p + m)]
        have hcap : Fin.cases (a 0 * algebraHochschildCast R A (by omega : 1 + p - 1 = p)
              (koszulGerstenhaberBracket (derivationCocyclesEquiv R A D).1 f) b)
            (fun k : Fin (p + m - p) ↦ a ⟨(k : ℕ) + p + 1, by have := k.isLt; omega⟩) =
            Function.update cTuple 0 (a 0 * ((D : Module.End R A) (f b) -
              ∑ i : Fin p, f (Function.update b i ((D : Module.End R A) (b i))))) := by
          ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
          · simp only [Fin.cases_zero, Function.update_self]
            congr 1; exact koszulGerstenhaberBracket_derivation_apply R A D f b
          · rw [Fin.cases_succ, Function.update_of_ne (Fin.succ_ne_zero k)]; rfl
        rw [hcap, mul_sub, (tprod R).map_update_sub, Finset.mul_sum]
        congr 1
        let g : A →ₗ[R] hochschildChains R A (p + m - p) :=
          MultilinearMap.toLinearMap (tprod R) cTuple 0
        have hg (u : A) : g u = tprod R (Function.update cTuple 0 u) := rfl
        simp_rw [← hg, map_sum]
      rw [← hdiff]; abel
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add]; rw [← sub_add_sub_comm, hx₁, hx₂]
  · have hlt : n < p := Nat.lt_of_not_le hpn
    simp [capContraction_of_lt R A hlt]

/-- Tamarkin–Tsygan Cartan commutator on Hochschild homology:
`L_D(x ⌢ y) - (L_D x) ⌢ y = x ⌢ {[D], y}_G`. -/
theorem homologyCap_lieDeriv_sub (D : derivationLieAlgebra R A) (n p : ℕ)
    (x : TauCeti.hochschildHomology R A n) (y : BimoduleCohomology R A A p) :
    hochschildHomologyLieDeriv R A D (n - p) (homologyCap R A n p x y) -
        homologyCap R A n p (hochschildHomologyLieDeriv R A D n x) y =
      homologyCap R A n p x
        (bimoduleCohomologyCast R A (by omega : 1 + p - 1 = p)
          (algebraHochschildKoszulBracket R A (by omega : 1 ≤ 1 + p)
            (BimoduleCohomology.mk R A A 1 (derivationCocyclesEquiv R A D)) y)) := by
  rcases TauCeti.hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A p y with ⟨f, rfl⟩
  simp only [homologyCap_mk, hochschildHomologyLieDeriv_mk,
    algebraHochschildKoszulBracket_mk, bimoduleCohomologyCast_mk,
    ← TauCeti.hochschildHomology.mk_sub]
  congr 1; apply Subtype.ext
  exact chainLieDeriv_capContraction_sub R A D p n f.1 z.1

/-- Degree-`0` Cartan identity: `ι_{D̃}(B_0 x) = L_D x` for `D ∈ Der_R(A, A)` and `x ∈ C_0(A)`. -/
theorem capContraction_one_connesChainB_zero (D : derivationLieAlgebra R A)
    (x : hochschildChains R A 0) :
    capContraction R A 1 1 (derivationCocyclesEquiv R A D).1 (connesChainB R A 0 x) =
      chainLieDeriv R A D 0 x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, map_smul, map_smul]; congr 1
    rw [connesChainB_def, LinearMap.comp_apply, LinearMap.comp_apply, cyclicChainNorm_zero,
      _root_.one_apply_eq_self, barChainContraction_tprod, LinearMap.sub_apply,
      _root_.one_apply_eq_self, cyclicChainOperator_tprod, map_sub, pow_one,
      neg_one_smul, map_neg, sub_neg_eq_add, capContraction_tprod R A (le_refl 1),
      capContraction_tprod R A (le_refl 1), chainLieDeriv_tprod, Fin.sum_univ_one]
    have h1 : (fun i : Fin 1 ↦ (Fin.cons 1 a : Fin 2 → A) ⟨(i : ℕ) + 1, by omega⟩) =
        fun _ : Fin 1 ↦ a 0 := by ext i; fin_cases i; simp
    have h2 : (fun i : Fin 1 ↦ ((Fin.cons (α := fun _ ↦ A) 1 a ∘ (finRotate 2).symm) : Fin 2 → A)
        ⟨(i : ℕ) + 1, by omega⟩) = fun _ : Fin 1 ↦ 1 := by
      ext i; fin_cases i
      change Fin.cons (α := fun _ ↦ A) 1 a ((finRotate 2).symm 1) = 1
      rw [show (finRotate 2).symm 1 = 0 by decide]; rfl
    rw [h1, h2, derivationCocyclesEquiv_apply_val, derivationCocyclesEquiv_apply_val,
      derivationLieAlgebra.apply_one_eq_zero, mul_zero]
    have hzero : (tprod R (Fin.cases (motive := fun _ ↦ A) (0 : A)
        (fun k : Fin (1 - 1) ↦
          (Fin.cons (α := fun _ ↦ A) 1 a ∘ (finRotate (0 + 1 + 1)).symm)
            ⟨(k : ℕ) + 1 + 1, by omega⟩))) = 0 :=
      (tprod R).map_coord_zero (0 : Fin (1 - 1 + 1)) (by simp)
    rw [hzero, add_zero]
    congr 1; ext j; fin_cases j; simp [one_mul]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

end CartanIdentity

/-! ### 2. Inner homotopy `chainInnerContraction` and triviality on `HH` and `HC` -/

section InnerHomotopy
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- Chain-level inner contraction `h_z : C_n(A) →ₗ[R] C_{n+1}(A)` inserting `z` at slots `≥ 1`. -/
def chainInnerContraction (z : A) (n : ℕ) :
    hochschildChains R A n →ₗ[R] hochschildChains R A (n + 1) :=
  PiTensorProduct.lift
    (cochainInnerContraction (R := R) (A := A) (M := hochschildChains R A (n + 1)) z n (tprod R))

theorem chainInnerContraction_def (z : A) (n : ℕ) :
    chainInnerContraction R A z n = PiTensorProduct.lift
      (cochainInnerContraction (R := R) (A := A) (M := hochschildChains R A (n + 1)) z n
        (tprod R)) := (rfl)

@[simp] theorem chainInnerContraction_tprod (z : A) {n : ℕ} (a : Fin (n + 1) → A) :
    chainInnerContraction R A z n (tprod R a) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • tprod R (j.succ.insertNth z a) := by
  rw [chainInnerContraction_def, PiTensorProduct.lift.tprod, cochainInnerContraction_apply]

private theorem compMultilinearMap_cochainInnerContraction {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (z : A) (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) M) :
    f.compMultilinearMap (cochainInnerContraction z n φ) =
      cochainInnerContraction z n (f.compMultilinearMap φ) := by
  ext a; simp [cochainInnerContraction_apply, map_sum, map_zsmul]

private theorem compMultilinearMap_hochschildCoboundary {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    f.compMultilinearMap (hochschildCoboundary R A M n φ) =
      hochschildCoboundary R A N n (f.compMultilinearMap φ) := by
  ext a; simp [hochschildCoboundary_apply, map_sum, map_zsmul]

/-- Degree-`0` inner homotopy identity: `b_0(h_z x) = L_{ad_z}(x)`. -/
theorem hochschildBoundary_chainInnerContraction_zero (z : A) (x : hochschildChains R A 0) :
    hochschildBoundary R A 0 (chainInnerContraction R A z 0 x) =
      chainLieDeriv R A (innerDerivation R z) 0 x := by
  have hcomp :
      (hochschildBoundary R A 0 ∘ₗ chainInnerContraction R A z 0).compMultilinearMap (tprod R) =
        (chainLieDeriv R A (innerDerivation R z) 0).compMultilinearMap (tprod R) := by
    have hL : (hochschildBoundary R A 0 ∘ₗ chainInnerContraction R A z 0).compMultilinearMap
        (tprod R) =
        cochainInnerContraction z 0
          (hochschildCoboundary R A (hochschildChains R A 0) 0 (tprod R)) := by
      have h1 : (hochschildBoundary R A 0 ∘ₗ chainInnerContraction R A z 0).compMultilinearMap
          (tprod R) =
          (hochschildBoundary R A 0).compMultilinearMap
            (cochainInnerContraction z 0 (tprod R)) := by
        ext a; simp [chainInnerContraction_def]
      rw [h1, compMultilinearMap_cochainInnerContraction]
      congr 1; ext a; simp [hochschildBoundary_def]
    have hR : (chainLieDeriv R A (innerDerivation R z) 0).compMultilinearMap (tprod R) =
        cochainLieDeriv (innerDerivation R z) 0 (tprod R) := by
      ext a; simp [chainLieDeriv_def]
    rw [hL, hR, cochainInnerContraction_hochschildCoboundary_zero]
  exact LinearMap.congr_fun (PiTensorProduct.ext hcomp) x

/-- Positive-degree inner homotopy identity:
`h_z(b_n x) + b_{n+1}(h_z x) = L_{ad_z}(x)` for `x ∈ C_{n+1}(A)`. -/
theorem hochschildBoundary_chainInnerContraction_add (z : A) (n : ℕ)
    (x : hochschildChains R A (n + 1)) :
    chainInnerContraction R A z n (hochschildBoundary R A n x) +
        hochschildBoundary R A (n + 1) (chainInnerContraction R A z (n + 1) x) =
      chainLieDeriv R A (innerDerivation R z) (n + 1) x := by
  have hcomp :
      (chainInnerContraction R A z n ∘ₗ hochschildBoundary R A n +
          hochschildBoundary R A (n + 1) ∘ₗ chainInnerContraction R A z (n + 1)).compMultilinearMap
          (tprod R) =
        (chainLieDeriv R A (innerDerivation R z) (n + 1)).compMultilinearMap (tprod R) := by
    have h1 : (chainInnerContraction R A z n ∘ₗ hochschildBoundary R A n).compMultilinearMap
        (tprod R) =
        hochschildCoboundary R A (hochschildChains R A (n + 1)) n
          (cochainInnerContraction z n (tprod R)) := by
      have h0 : (chainInnerContraction R A z n ∘ₗ hochschildBoundary R A n).compMultilinearMap
          (tprod R) =
          (chainInnerContraction R A z n).compMultilinearMap
            (hochschildCoboundary R A (hochschildChains R A n) n (tprod R)) := by
        ext a; simp [hochschildBoundary_def]
      rw [h0, compMultilinearMap_hochschildCoboundary]
      congr 1; ext a; simp [chainInnerContraction_def]
    have h2 : (hochschildBoundary R A (n + 1) ∘ₗ
          chainInnerContraction R A z (n + 1)).compMultilinearMap (tprod R) =
        cochainInnerContraction z (n + 1)
          (hochschildCoboundary R A (hochschildChains R A (n + 1)) (n + 1) (tprod R)) := by
      have h0 : (hochschildBoundary R A (n + 1) ∘ₗ
            chainInnerContraction R A z (n + 1)).compMultilinearMap (tprod R) =
          (hochschildBoundary R A (n + 1)).compMultilinearMap
            (cochainInnerContraction z (n + 1) (tprod R)) := by
        ext a; simp [chainInnerContraction_def]
      rw [h0, compMultilinearMap_cochainInnerContraction]
      congr 1; ext a; simp [hochschildBoundary_def]
    have hadd : (chainInnerContraction R A z n ∘ₗ hochschildBoundary R A n +
          hochschildBoundary R A (n + 1) ∘ₗ chainInnerContraction R A z (n + 1)).compMultilinearMap
          (tprod R) =
        hochschildCoboundary R A (hochschildChains R A (n + 1)) n
            (cochainInnerContraction z n (tprod R)) +
          cochainInnerContraction z (n + 1)
            (hochschildCoboundary R A (hochschildChains R A (n + 1)) (n + 1) (tprod R)) := by
      rw [← h1, ← h2]; ext a; rfl
    have hR : (chainLieDeriv R A (innerDerivation R z) (n + 1)).compMultilinearMap (tprod R) =
        cochainLieDeriv (innerDerivation R z) (n + 1) (tprod R) := by
      ext a; simp [chainLieDeriv_def]
    rw [hadd, hR, hochschildCoboundary_cochainInnerContraction_add]
  exact LinearMap.congr_fun (PiTensorProduct.ext hcomp) x

theorem chainInnerContraction_mem_cyclicRelSubmodule (z : A) (n : ℕ)
    {x : hochschildChains R A n} (hx : x ∈ cyclicRelSubmodule R A n) :
    chainInnerContraction R A z n x ∈ cyclicRelSubmodule R A (n + 1) := by
  rcases (mem_cyclicRelSubmodule_iff R A).1 hx with ⟨u, rfl⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  let q : hochschildChains R A (n + 1) →ₗ[R] cyclicChains R A (n + 1) :=
    (cyclicRelSubmodule R A (n + 1)).mkQ
  let φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) (cyclicChains R A (n + 1)) :=
    q.compMultilinearMap (tprod R)
  have hcyc : φ ∈ cyclicCochains R A (cyclicChains R A (n + 1)) (n + 1) := by
    rw [mem_cyclicCochains_iff]; intro b
    have hq : q (cyclicChainOperator R A (n + 1) (tprod R b)) = q (tprod R b) := by
      symm; rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((mem_cyclicRelSubmodule_iff R A).2 ⟨tprod R b, rfl⟩)
    rw [cyclicChainOperator_tprod, map_zsmul] at hq
    have hsym : (-1 : ℤ) ^ (n + 1) • q (tprod R b) = φ (b ∘ (finRotate (n + 2)).symm) := by
      calc
        (-1 : ℤ) ^ (n + 1) • q (tprod R b)
          = (-1 : ℤ) ^ (n + 1) •
              ((-1 : ℤ) ^ (n + 1) • q (tprod R (b ∘ (finRotate (n + 2)).symm))) := by
            rw [hq]
        _ = ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1)) •
              q (tprod R (b ∘ (finRotate (n + 2)).symm)) := by
            rw [← mul_smul]
        _ = φ (b ∘ (finRotate (n + 2)).symm) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]; rfl
    exact hsym.symm
  have hcyc' := (mem_cyclicCochains_iff.1 (cochainInnerContraction_mem_cyclicCochains z n hcyc))
  have hkill : (q ∘ₗ chainInnerContraction R A z n) ∘ₗ (1 - cyclicChainOperator R A n) = 0 := by
    apply PiTensorProduct.ext; ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      _root_.one_apply_eq_self, map_sub, cyclicChainOperator_tprod, map_zsmul, LinearMap.zero_apply]
    have hev (c : Fin (n + 1) → A) :
        q (chainInnerContraction R A z n (tprod R c)) = cochainInnerContraction z n φ c := by
      rw [chainInnerContraction_tprod, map_sum, cochainInnerContraction_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul]; rfl
    rw [hev, hev, hcyc' a, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_smul, sub_self]
  exact LinearMap.congr_fun hkill u

/-- Inner contraction homotopy descended to cyclic chains `C^λ_n(A) →ₗ[R] C^λ_{n+1}(A)`. -/
def cyclicChainInnerContraction (z : A) (n : ℕ) :
    cyclicChains R A n →ₗ[R] cyclicChains R A (n + 1) :=
  (cyclicRelSubmodule R A n).liftQ
    ((cyclicRelSubmodule R A (n + 1)).mkQ ∘ₗ chainInnerContraction R A z n)
    fun _ hx ↦ LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
      (chainInnerContraction_mem_cyclicRelSubmodule R A z n hx))

@[simp] theorem cyclicChainInnerContraction_mk (z : A) (n : ℕ) (x : hochschildChains R A n) :
    cyclicChainInnerContraction R A z n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (chainInnerContraction R A z n x) := (rfl)

/-- Every inner derivation `ad_z` acts as `0` on Hochschild homology `HH_n(A)`. -/
theorem hochschildHomologyLieDeriv_innerDerivation_eq_zero (z : A) (n : ℕ) :
    hochschildHomologyLieDeriv R A (innerDerivation R z) n = 0 := by
  apply LinearMap.ext; intro x
  rcases TauCeti.hochschildHomology.mk_surjective n x with ⟨c, rfl⟩
  rw [hochschildHomologyLieDeriv_mk, LinearMap.zero_apply,
    TauCeti.hochschildHomology.mk_eq_zero_iff]
  cases n with
  | zero =>
    exact ⟨chainInnerContraction R A z 0 c.1,
      hochschildBoundary_chainInnerContraction_zero R A z c.1⟩
  | succ m =>
    refine ⟨chainInnerContraction R A z (m + 1) c.1, ?_⟩
    have hc : hochschildBoundary R A m c.1 = 0 := by
      let v : hochschildChains R A (m + 1) := c.1
      have hm : v ∈ hochschildCycles R A (m + 1) := c.2
      rwa [hochschildCycles_succ, LinearMap.mem_ker] at hm
    have hadd := hochschildBoundary_chainInnerContraction_add R A z m c.1
    rwa [hc, map_zero, zero_add] at hadd

/-- Every inner derivation `ad_z` acts as `0` on cyclic homology `HC_n(A)`. -/
theorem cyclicHomologyLieDeriv_innerDerivation_eq_zero (z : A) (n : ℕ) :
    cyclicHomologyLieDeriv R A (innerDerivation R z) n = 0 := by
  apply LinearMap.ext; intro x
  rcases TauCeti.cyclicHomology.mk_surjective n x with ⟨c, rfl⟩
  rw [cyclicHomologyLieDeriv_mk, LinearMap.zero_apply, TauCeti.cyclicHomology.mk_eq_zero_iff]
  cases n with
  | zero =>
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A 0) c.1
    refine ⟨cyclicChainInnerContraction R A z 0 c.1, ?_⟩
    change cyclicBoundary R A 0 (cyclicChainInnerContraction R A z 0 c.1) =
      cyclicChainLieDeriv R A (innerDerivation R z) 0 c.1
    rw [← hu, cyclicChainInnerContraction_mk, cyclicBoundary_mk, cyclicChainLieDeriv_mk,
      hochschildBoundary_chainInnerContraction_zero]
  | succ m =>
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A (m + 1)) c.1
    refine ⟨cyclicChainInnerContraction R A z (m + 1) c.1, ?_⟩
    have hc : cyclicBoundary R A m (Submodule.Quotient.mk u) = 0 := by
      have hm : (Submodule.Quotient.mk u : cyclicChains R A (m + 1)) ∈ cyclicCycles R A (m + 1) :=
        hu ▸ c.2
      rwa [cyclicCycles_succ, LinearMap.mem_ker] at hm
    change cyclicBoundary R A (m + 1) (cyclicChainInnerContraction R A z (m + 1) c.1) =
      cyclicChainLieDeriv R A (innerDerivation R z) (m + 1) c.1
    rw [← hu, cyclicChainInnerContraction_mk, cyclicBoundary_mk, cyclicChainLieDeriv_mk]
    have hadd := congrArg (Submodule.Quotient.mk (p := cyclicRelSubmodule R A (m + 1)))
      (hochschildBoundary_chainInnerContraction_add R A z m u)
    rw [Submodule.Quotient.mk_add] at hadd
    have hkill : (Submodule.Quotient.mk (chainInnerContraction R A z m
        (hochschildBoundary R A m u)) : cyclicChains R A (m + 1)) = 0 := by
      rw [← cyclicChainInnerContraction_mk, ← cyclicBoundary_mk, hc, map_zero]
    rwa [hkill, zero_add] at hadd

end InnerHomotopy

/-! ### 3. Characteristic-free `R[X]` witnesses -/

section PolynomialWitnesses
variable (R : Type u) [CommRing R]

private theorem polynomial_hochschildBoundary_zero :
    hochschildBoundary R R[X] 0 = 0 := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, hochschildBoundary_def,
    PiTensorProduct.lift.tprod, hochschildCoboundary_zero_apply, LinearMap.zero_apply]
  rw [mul_comm, sub_self]

/-- Trace map `C_0(R[X]) →ₗ[R] R[X]` extracting `a_0`. -/
def polynomialChainZeroEquiv : hochschildChains R R[X] 0 ≃ₗ[R] R[X] :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

@[simp] theorem polynomialChainZeroEquiv_tprod (a : Fin 1 → R[X]) :
    polynomialChainZeroEquiv R (tprod R a) = a 0 :=
  PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) a

/-- Kähler `1`-form trace map `C_1(R[X]) →ₗ[R] R[X]` sending `p ⊗ q ↦ p * q'`. -/
def polynomialKaehlerTrace : hochschildChains R R[X] 1 →ₗ[R] R[X] :=
  PiTensorProduct.lift (MultilinearMap.mk'
    (fun a : Fin 2 → R[X] ↦ a 0 * Polynomial.derivative (a 1))
    (fun a i x y ↦ by fin_cases i <;> simp [add_mul, mul_add])
    (fun a i c x ↦ by fin_cases i <;> simp))

@[simp] theorem polynomialKaehlerTrace_tprod (a : Fin 2 → R[X]) :
    polynomialKaehlerTrace R (tprod R a) = a 0 * Polynomial.derivative (a 1) := by
  rw [polynomialKaehlerTrace, PiTensorProduct.lift.tprod]; rfl

theorem polynomialKaehlerTrace_hochschildBoundary_one (y : hochschildChains R R[X] 2) :
    polynomialKaehlerTrace R (hochschildBoundary R R[X] 1 y) = 0 := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    have h0 : polynomialKaehlerTrace R (hochschildBoundary R R[X] 1 (tprod R a)) = 0 := by
      rw [hochschildBoundary_def, PiTensorProduct.lift.tprod, hochschildCoboundary_one_apply,
        map_add, map_sub, polynomialKaehlerTrace_tprod, polynomialKaehlerTrace_tprod,
        polynomialKaehlerTrace_tprod]
      simp [Polynomial.derivative_mul]; ring
    rw [map_smul, map_smul, h0, smul_zero]
  | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Descended Kähler `1`-form trace `HH_1(R[X]) →ₗ[R] R[X]`. -/
def polynomialHomologyOneKaehlerTrace : TauCeti.hochschildHomology R R[X] 1 →ₗ[R] R[X] :=
  TauCeti.hochschildHomology.desc
    (polynomialKaehlerTrace R ∘ₗ (hochschildCycles R R[X] 1).subtype)
    (fun y ↦ polynomialKaehlerTrace_hochschildBoundary_one R y)

@[simp] theorem polynomialHomologyOneKaehlerTrace_mk (z : hochschildCycles R R[X] 1) :
    polynomialHomologyOneKaehlerTrace R (TauCeti.hochschildHomology.mk z) =
      polynomialKaehlerTrace R z.1 :=
  TauCeti.hochschildHomology.desc_mk _ _ z

/-- Over every nontrivial commutative ring `R`, `d/dX` acts nontrivially on `HH_0(R[X])`. -/
theorem hochschildHomologyLieDeriv_polynomialDerivative_zero_ne_zero [Nontrivial R] :
    hochschildHomologyLieDeriv R R[X] (polynomialDerivativeLie R) 0 ≠ 0 := by
  intro hzero
  let z₀ : hochschildCycles R R[X] 0 :=
    ⟨tprod R ![Polynomial.X], by rw [hochschildCycles_zero]; trivial⟩
  have hmk := LinearMap.congr_fun hzero (TauCeti.hochschildHomology.mk z₀)
  rw [hochschildHomologyLieDeriv_mk, LinearMap.zero_apply,
    TauCeti.hochschildHomology.mk_eq_zero_iff] at hmk
  rcases hmk with ⟨y, hy⟩
  rw [polynomial_hochschildBoundary_zero, LinearMap.zero_apply] at hy
  have heq : chainLieDeriv R R[X] (polynomialDerivativeLie R) 0 (tprod R ![Polynomial.X]) = 0 :=
    hy.symm
  rw [chainLieDeriv_tprod, Fin.sum_univ_one] at heq
  have hval := congrArg (polynomialChainZeroEquiv R) heq
  rw [map_zero, polynomialChainZeroEquiv_tprod] at hval
  simp [coe_polynomialDerivativeLie] at hval

/-- Over every nontrivial commutative ring `R`, `d/dX` acts nontrivially on `HH_1(R[X])`
(detected by the Kähler trace `[X ⊗ X] ↦ [1 ⊗ X + X ⊗ 1] ↦ 1 ≠ 0`). -/
theorem hochschildHomologyLieDeriv_polynomialDerivative_one_ne_zero [Nontrivial R] :
    hochschildHomologyLieDeriv R R[X] (polynomialDerivativeLie R) 1 ≠ 0 := by
  intro hzero
  let c₁ : hochschildChains R R[X] 1 := tprod R ![Polynomial.X, Polynomial.X]
  have hc₁ : c₁ ∈ hochschildCycles R R[X] 1 := by
    rw [hochschildCycles_succ, LinearMap.mem_ker, polynomial_hochschildBoundary_zero,
      LinearMap.zero_apply]
  have hmk := LinearMap.congr_fun hzero (TauCeti.hochschildHomology.mk ⟨c₁, hc₁⟩)
  rw [LinearMap.zero_apply] at hmk
  have htr := congrArg (polynomialHomologyOneKaehlerTrace R) hmk
  rw [map_zero, hochschildHomologyLieDeriv_mk, polynomialHomologyOneKaehlerTrace_mk] at htr
  change polynomialKaehlerTrace R (chainLieDeriv R R[X] (polynomialDerivativeLie R) 1 c₁) = 0
    at htr
  rw [chainLieDeriv_tprod, Fin.sum_univ_two, map_add] at htr
  simp [coe_polynomialDerivativeLie] at htr

/-- Over every nontrivial commutative ring `R`, `d/dX` acts nontrivially on `HC^{bic}_0(R[X])`. -/
theorem bicomplexCyclicHomologyLieDeriv_polynomialDerivative_zero_ne_zero [Nontrivial R] :
    bicomplexCyclicHomologyLieDeriv R R[X] (polynomialDerivativeLie R) 0 ≠ 0 := by
  intro hzero
  let x₀ : positiveCyclicChains R R[X] 0 :=
    DirectSum.lof R ℕ (fun k ↦ hochschildChainsInt R R[X] (0 - 2 * (k : ℤ))) 0
      (tprod R ![Polynomial.X])
  have hx₀ : x₀ ∈ positiveCyclicCycles R R[X] 0 := by
    rw [mem_gradedCycles_iff]; apply DFinsupp.ext; intro j
    rw [positiveCyclicDifferential_apply, DirectSum.zero_apply]
    have h0 : hochschildBoundaryInt R R[X] (0 - 2 * (j : ℤ)) (x₀ j) = 0 := by
      cases j with
      | zero =>
        change hochschildBoundaryInt R R[X] 0 (x₀ 0) = 0
        rw [hochschildBoundaryInt_zero, LinearMap.zero_apply]
      | succ k => exact hochschildChainsInt_eq_zero_of_neg R R[X] (by omega) _
    have hB : connesChainBInt R R[X] (0 - 2 * ((j + 1 : ℕ) : ℤ)) (x₀ (j + 1)) = 0 := by
      have hx : x₀ (j + 1) = 0 := by
        dsimp [x₀]; simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
      rw [hx, map_zero]
    rw [h0, hB, map_zero, map_zero, add_zero]
  have hmk := LinearMap.congr_fun hzero (gradedHomology.mk ⟨x₀, hx₀⟩)
  rw [bicomplexCyclicHomologyLieDeriv_mk, LinearMap.zero_apply, gradedHomology.mk_eq_zero_iff]
    at hmk
  rcases hmk with ⟨y, hy⟩
  have hj0 := congrArg (polynomialChainZeroEquiv R)
    (congrArg (gradedCast R (hochschildChainsInt R R[X]) (by omega : 0 - 2 * (0 : ℤ) = 0))
      (DFunLike.congr_fun hy 0))
  change polynomialChainZeroEquiv R (gradedCast R (hochschildChainsInt R R[X])
      (by omega : 0 - 2 * (0 : ℤ) = 0) ((gradedCast R (positiveCyclicChains R R[X])
        (by omega : (0 : ℤ) + 1 - 1 = 0)
        (positiveCyclicDifferential R R[X] ((0 : ℤ) + 1) y)) 0)) =
      polynomialChainZeroEquiv R (gradedCast R (hochschildChainsInt R R[X])
        (by omega : 0 - 2 * (0 : ℤ) = 0)
        (positiveCyclicChainLieDeriv R R[X] (polynomialDerivativeLie R) 0 x₀ 0)) at hj0
  have hpos : ∀ {a b : ℤ} (h : a = b) (z : positiveCyclicChains R R[X] a),
      (gradedCast R (positiveCyclicChains R R[X]) h z) 0 =
        gradedCast R (hochschildChainsInt R R[X])
          (by rw [h] : a - 2 * (0 : ℤ) = b - 2 * (0 : ℤ)) (z 0) :=
    fun h z ↦ by subst h; simp [gradedCast_refl]
  have hlhs : polynomialChainZeroEquiv R (gradedCast R (hochschildChainsInt R R[X])
      (by omega : 0 - 2 * (0 : ℤ) = 0) ((gradedCast R (positiveCyclicChains R R[X])
        (by omega : (0 : ℤ) + 1 - 1 = 0)
        (positiveCyclicDifferential R R[X] ((0 : ℤ) + 1) y)) 0)) = 0 := by
    have h0 : gradedCast R (hochschildChainsInt R R[X]) (by omega : 0 - 2 * (0 : ℤ) = 0)
        ((gradedCast R (positiveCyclicChains R R[X]) (by omega : (0 : ℤ) + 1 - 1 = 0)
          (positiveCyclicDifferential R R[X] ((0 : ℤ) + 1) y)) 0) =
        hochschildBoundary R R[X] 0 (gradedCast R (hochschildChainsInt R R[X])
          (by omega : (0 : ℤ) + 1 - 2 * (0 : ℤ) = 1) (y 0)) := by
      rw [hpos, gradedCast_trans, positiveCyclicDifferential_apply,
        hochschildChainsInt_eq_zero_of_neg R R[X] (by omega) (y (0 + 1)),
        map_zero, map_zero, add_zero, gradedCast_trans]
      have hstep : ∀ {m : ℤ} (hm : m = ((0 + 1 : ℕ) : ℤ))
          (z : hochschildChainsInt R R[X] m),
          gradedCast R (hochschildChainsInt R R[X]) (by omega : m - 1 = 0)
            (hochschildBoundaryInt R R[X] m z) =
          hochschildBoundary R R[X] 0 (gradedCast R (hochschildChainsInt R R[X]) hm z) := by
        intro m hm z; subst hm
        rw [hochschildBoundaryInt_ofNat_succ R R[X] 0 z, gradedCast_trans, gradedCast_refl,
          gradedCast_refl]
      exact hstep (by omega : (0 : ℤ) + 1 - 2 * (0 : ℤ) = ((0 + 1 : ℕ) : ℤ)) (y 0)
    rw [h0, polynomial_hochschildBoundary_zero, LinearMap.zero_apply, map_zero]
  have hrhs : polynomialChainZeroEquiv R (gradedCast R (hochschildChainsInt R R[X])
      (by omega : 0 - 2 * (0 : ℤ) = 0) (positiveCyclicChainLieDeriv R R[X]
        (polynomialDerivativeLie R) 0 x₀ 0)) = (1 : R[X]) := by
    have hx00 : x₀ 0 = gradedCast R (hochschildChainsInt R R[X])
        (by omega : (0 : ℤ) = 0 - 2 * (0 : ℤ)) (tprod R ![Polynomial.X]) := by
      dsimp [x₀]; simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [positiveCyclicChainLieDeriv_apply, hx00, chainLieDerivInt_cast, gradedCast_trans,
      gradedCast_refl]
    rw [show chainLieDerivInt R R[X] (polynomialDerivativeLie R) 0 (tprod R ![Polynomial.X]) =
        chainLieDeriv R R[X] (polynomialDerivativeLie R) 0 (tprod R ![Polynomial.X]) from
      LinearMap.congr_fun (chainLieDerivInt_ofNat R R[X] (polynomialDerivativeLie R) 0) _]
    rw [chainLieDeriv_tprod, Fin.sum_univ_one]
    simp [coe_polynomialDerivativeLie]
  rw [hlhs, hrhs] at hj0
  exact one_ne_zero hj0.symm

/-- Over every nontrivial commutative ring `R`, `d/dX` acts nontrivially on `HC^-_1(R[X])`
(detected via `I_1 : HC^-_1(R[X]) → HH_1(R[X])` and the Kähler trace). -/
theorem negativeCyclicHomologyLieDeriv_polynomialDerivative_one_ne_zero [Nontrivial R] :
    negativeCyclicHomologyLieDeriv R R[X] (polynomialDerivativeLie R) 1 ≠ 0 := by
  intro hzero
  let x₁ : negativeCyclicChains R R[X] 1
    | 0 => tprod R ![Polynomial.X, Polynomial.X]
    | _ + 1 => 0
  have hx₁ : x₁ ∈ negativeCyclicCycles R R[X] 1 := by
    rw [mem_gradedCycles_iff]; ext k; rcases k with _ | _ | k
    · simp only [negativeCyclicDifferential_apply_zero, Pi.zero_apply]
      have h0 : hochschildBoundaryInt R R[X] (1 + 2 * (0 : ℤ)) (x₁ 0) = 0 := by
        change hochschildBoundaryInt R R[X] ((0 + 1 : ℕ) : ℤ)
          (tprod R ![Polynomial.X, Polynomial.X]) = 0
        rw [hochschildBoundaryInt_ofNat_succ, polynomial_hochschildBoundary_zero,
          LinearMap.zero_apply, map_zero]
      rw [h0, map_zero]
    · simp only [negativeCyclicDifferential_apply_succ, Pi.zero_apply]
      have hB : connesChainBInt R R[X] (1 + 2 * ((0 : ℕ) : ℤ)) (x₁ 0) = 0 := by
        change connesChainBInt R R[X] ((1 : ℕ) : ℤ) (tprod R ![Polynomial.X, Polynomial.X]) = 0
        rw [connesChainBInt_ofNat, connesChainB_def, LinearMap.comp_apply, LinearMap.comp_apply]
        have hN : cyclicChainNorm R R[X] 1 (tprod R ![Polynomial.X, Polynomial.X]) = 0 := by
          have ha : (![Polynomial.X, Polynomial.X] : Fin 2 → R[X]) = fun _ ↦ Polynomial.X := by
            ext i; fin_cases i <;> rfl
          rw [ha, cyclicChainNorm_tprod, Finset.sum_range_succ, Finset.sum_range_one]
          simp [Function.comp_def]
        rw [hN, map_zero, map_zero, map_zero]
      rw [show x₁ (0 + 1) = 0 from rfl, hB, map_zero, map_zero, add_zero]
    · simp only [negativeCyclicDifferential_apply_succ, Pi.zero_apply]
      have h1 : x₁ (k + 1 + 1) = 0 := rfl
      have h2 : x₁ (k + 1) = 0 := rfl
      rw [h1, h2, map_zero, map_zero, map_zero, map_zero, add_zero]
  have hmk := LinearMap.congr_fun hzero (gradedHomology.mk ⟨x₁, hx₁⟩)
  rw [LinearMap.zero_apply] at hmk
  have hEdge := congrArg (negativeCyclicToHochschild R R[X] 1) hmk
  rw [map_zero] at hEdge
  change negativeCyclicToHochschild R R[X] 1 (negativeCyclicHomologyLieDeriv R R[X]
    (polynomialDerivativeLie R) ((1 : ℕ) : ℤ) (gradedHomology.mk ⟨x₁, hx₁⟩)) = 0 at hEdge
  rw [negativeCyclicToHochschild_lieDeriv] at hEdge
  have htr := congrArg (polynomialHomologyOneKaehlerTrace R) hEdge
  rw [map_zero] at htr
  have hcalc : polynomialHomologyOneKaehlerTrace R (hochschildHomologyLieDeriv R R[X]
      (polynomialDerivativeLie R) 1 (negativeCyclicToHochschild R R[X] 1
        (gradedHomology.mk ⟨x₁, hx₁⟩))) = 1 := by
    rw [negativeCyclicToHochschild_apply, negativeCyclicToHochschildInt_mk,
      hochschildHomologyIntEquiv_mk, hochschildHomologyLieDeriv_mk,
      polynomialHomologyOneKaehlerTrace_mk]
    have hx0 : negativeCyclicEdgeProj R R[X] 1 x₁ =
        (tprod R ![Polynomial.X, Polynomial.X] : hochschildChains R R[X] 1) := by
      rw [negativeCyclicEdgeProj_apply]
      exact gradedCast_refl R (C := hochschildChainsInt R R[X]) (i := (1 : ℤ)) (x₁ 0)
    change polynomialKaehlerTrace R (chainLieDeriv R R[X] (polynomialDerivativeLie R) 1
      (negativeCyclicEdgeProj R R[X] 1 x₁)) = 1
    rw [hx0, chainLieDeriv_tprod, Fin.sum_univ_two, map_add]
    simp [coe_polynomialDerivativeLie]
  rw [hcalc] at htr
  exact one_ne_zero htr

/-- Cartan commutator witness on `R[X]`: `[L_{d/dX}, ι_X]([1]) = [1] ≠ 0` in `HH_0(R[X])`
over any `[CommRing R] [Nontrivial R]`. -/
theorem cartanCommutator_polynomial_ne_zero [Nontrivial R] :
    let D := polynomialDerivativeLie R
    let x1 : TauCeti.hochschildHomology R R[X] 0 :=
      TauCeti.hochschildHomology.mk ⟨tprod R ![1], by rw [hochschildCycles_zero]; trivial⟩
    let cX : BimoduleCohomology R R[X] R[X] 0 :=
      (BimoduleCohomology.zeroEquiv R R[X]).symm ⟨Polynomial.X, by
        rw [Subalgebra.mem_center_iff]; intro _; exact mul_comm _ _⟩
    hochschildHomologyLieDeriv R R[X] D 0 (homologyCap R R[X] 0 0 x1 cX) -
        homologyCap R R[X] 0 0 (hochschildHomologyLieDeriv R R[X] D 0 x1) cX = x1 ∧
      x1 ≠ 0 := by
  intro D x1 cX
  have hcart := homologyCap_lieDeriv_sub R R[X] D 0 0 x1 cX
  have hbr : bimoduleCohomologyCast R R[X] (by omega : 1 + 0 - 1 = 0)
      (algebraHochschildKoszulBracket R R[X] (by omega : 1 ≤ 1 + 0)
        (BimoduleCohomology.mk R R[X] R[X] 1 (derivationCocyclesEquiv R R[X] D)) cX) =
      algebraHochschildCupUnit R R[X] := by
    rw [bimoduleCohomologyCast_refl]
    apply (BimoduleCohomology.zeroEquiv R R[X]).injective
    apply Subtype.ext
    have hdk := algebraHochschildKoszulBracket_derivation_center D ⟨Polynomial.X, by
      rw [Subalgebra.mem_center_iff]; intro _; exact mul_comm _ _⟩
    change ((BimoduleCohomology.zeroEquiv R R[X]
      (algebraHochschildKoszulBracket R R[X] (by decide : 1 ≤ 1 + 0)
        (BimoduleCohomology.mk R R[X] R[X] 1 (derivationCocyclesEquiv R R[X] D)) cX) :
        Subalgebra.center R R[X]) : R[X]) = _
    rw [hdk]
    have hc : (D : Module.End R R[X]) Polynomial.X = 1 := by
      simp [D, coe_polynomialDerivativeLie]
    rw [hc, algebraHochschildCupUnit_def, BimoduleCohomology.zeroEquiv_mk]
    exact (hochschildCupUnit_apply (R := R) (A := R[X]) 0).symm
  rw [hbr, homologyCap_cupUnit] at hcart
  refine ⟨hcart, fun hx1 ↦ ?_⟩
  rw [TauCeti.hochschildHomology.mk_eq_zero_iff] at hx1
  rcases hx1 with ⟨y, hy⟩
  rw [polynomial_hochschildBoundary_zero, LinearMap.zero_apply] at hy
  have h1 := congrArg (polynomialChainZeroEquiv R) hy
  simp only [map_zero, polynomialChainZeroEquiv_tprod, Matrix.cons_val_fin_one] at h1
  exact zero_ne_one h1

end PolynomialWitnesses

end Hochschild
