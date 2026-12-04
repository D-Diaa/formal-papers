module

public import PaperLib.NumberTheory.ArithmeticGeometry.AxKatz.Basic

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.Group.AddChar

/-!
# Sharpness of the Ax–Katz Congruence Exponent

We prove that the Ax–Katz `q`-adic congruence exponent `Nat.axKatzExponent n d d` is sharp across
all finite fields `F` and all positive integers `(d, n)`: there always exists a polynomial
`f : MvPolynomial (Fin n) F` of total degree `d` whose number of affine zeros over `F` is not
divisible by `Fintype.card F ^ (Nat.axKatzExponent n d d + 1)`.

For `n ≤ d`, sharpness is realized by the norm form of the degree-`d` finite field extension of
`F` restricted to `n` coordinates. For `d = 1 < n`, a single coordinate `X 0` suffices. For
`2 ≤ d < n`, we construct disjoint block-monomial polynomials `(∑ b, ∏ j, X ⟨b, j⟩) - 1`, compute
their exact zero count via an additive character orthogonality sum, and extract the exact `q`-adic
valuation.

## Main declarations

- `MvPolynomial.exists_totalDegree_eq_and_card_zero_eq_one`: restricted norm form of total degree
  `d` in `n ≤ d` variables over a finite field with a unique affine zero.
- `MvPolynomial.exists_totalDegree_eq_and_not_card_pow_succ_dvd`: sharpness of the Ax–Katz
  `q`-adic congruence exponent across all finite fields and positive integers `(d, n)`.
-/

public section

namespace MvPolynomial
section Sharpness

/-- **Restricted norm form over a finite field.** For every finite field `F` and positive integers
`n ≤ d`, there exists an `n`-variable polynomial `f` over `F` of total degree `d` whose only affine
zero in `F^n` is the origin (so its affine zero count is `1`). -/
theorem exists_totalDegree_eq_and_card_zero_eq_one {F : Type*} [Field F] [Finite F] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hnd : n ≤ d) :
    ∃ f : MvPolynomial (Fin n) F,
      f.totalDegree = d ∧ Nat.card {x : Fin n → F // eval x f = 0} = 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _⟩ := CharP.exists F; have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩; have _ : NeZero d := ⟨hd.ne'⟩
  let E := FiniteField.Extension F p d
  let b : Module.Basis (Fin d) F E :=
    (Module.finBasis F E).reindex (finCongr (FiniteField.finrank_extension F p d))
  let emb : Fin n → Fin d := Fin.castLE hnd
  let M_mat : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) F) :=
    Matrix.of fun r c ↦ ∑ i : Fin n, C (Algebra.leftMulMatrix b (b (emb i)) r c) * X i
  set f : MvPolynomial (Fin n) F := M_mat.det with hf_def
  have hdet_hom : f.IsHomogeneous d := by
    rw [hf_def, Matrix.det_apply']
    refine IsHomogeneous.sum _ _ _ fun σ_perm _ ↦ ?_
    have hprod : (∏ r : Fin d, M_mat (σ_perm r) r).IsHomogeneous (∑ _r : Fin d, 1) :=
      IsHomogeneous.prod _ _ _ fun r _ ↦ by
        change (∑ i, C (Algebra.leftMulMatrix b (b (emb i)) (σ_perm r) r) * X i).IsHomogeneous 1
        exact IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X _ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ_perm) with hε | hε <;>
      [simpa [hε] using hprod; simpa [hε] using hprod.neg]
  have heval : ∀ x : Fin n → F, eval x f = Algebra.norm F (∑ i : Fin n, x i • b (emb i)) := by
    intro x; rw [Algebra.norm_eq_matrix_det b, hf_def, RingHom.map_det]
    congr 1; ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_mat, Matrix.of_apply, map_sum,
      map_mul, eval_C, eval_X, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    let i₀ : Fin n := ⟨0, hn⟩; have h0 : eval (Pi.single i₀ (1 : F)) f = 0 := by rw [hf0, map_zero]
    rw [heval, Fintype.sum_eq_single i₀ (fun _ hj ↦ by simp [Pi.single_eq_of_ne hj]),
      Pi.single_eq_same, one_smul, Algebra.norm_eq_zero_iff] at h0; exact (b.ne_zero (emb i₀)) h0
  have hzero : ∀ x : Fin n → F, eval x f = 0 ↔ x = 0 := fun x ↦ by
    rw [heval x, Algebra.norm_eq_zero_iff]
    exact ⟨fun hsum ↦ funext fun i ↦ Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp emb (Fin.castLE_injective hnd)) x hsum i,
      fun hx ↦ by subst hx; simp⟩
  let _ : Unique {x : Fin n → F // eval x f = 0} :=
    { default := ⟨0, (hzero 0).mpr rfl⟩, uniq := fun ⟨x, hx⟩ ↦ Subtype.ext ((hzero x).mp hx) }
  exact ⟨f, hdet_hom.totalDegree hf_ne, Nat.card_unique⟩

private lemma block_monomial_totalDegree {F : Type*} [Field F] {k : ℕ}
    (s : Fin k → ℕ) (hs : ∀ b : Fin k, 2 ≤ s b) :
    ((∑ b : Fin k, ∏ j : Fin (s b), (X ⟨b, j⟩ : MvPolynomial (Σ b : Fin k, Fin (s b)) F)) -
      1).totalDegree = Finset.univ.sup s := by
  let V := Σ b : Fin k, Fin (s b); set g : MvPolynomial V F := (∑ b, ∏ j, X ⟨b, j⟩) - 1
  refine le_antisymm ?_ (Finset.sup_le fun b _ ↦ ?_)
  · rw [show g = (∑ b : Fin k, ∏ j : Fin (s b), X ⟨b, j⟩) + (-1) from sub_eq_add_neg _ _]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun b _ ↦ (totalDegree_finsetProd _ _).trans ?_)) (by simp))
    rw [Finset.sum_congr rfl fun _ _ ↦ totalDegree_X _, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]; exact Finset.le_sup (f := s) (Finset.mem_univ b)
  · let inj_b : Fin (s b) → V := fun j ↦ ⟨b, j⟩
    have hinj : Function.Injective inj_b := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
    let h_b : MvPolynomial (Fin (s b)) F := (∏ j : Fin (s b), X j) - 1
    have hkill : g.killCompl hinj = h_b := by
      simp only [g, h_b, killCompl, map_sub, map_sum, map_prod, aeval_X, map_one]; congr 1
      rw [Finset.sum_eq_single b]
      · exact Finset.prod_congr rfl fun j _ ↦ by
          rw [dite_eq_left ⟨j, rfl⟩, Equiv.ofInjective_symm_apply]
      · intro b' _ hb'; rw [Finset.prod_congr rfl fun j _ ↦ dite_eq_right (fun ⟨i, hi⟩ ↦ hb'
          (Sigma.mk.inj_iff.mp hi.symm).1), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          zero_pow (by have := hs b'; omega)]
      · simp
    let proj_b : V → Fin (s b) := fun v ↦
      if hv : v.1 = b then hv ▸ v.2 else ⟨0, by have := hs b; omega⟩
    have h_le : h_b.totalDegree ≤ g.totalDegree := by
      rw [← show rename proj_b (rename inj_b (g.killCompl hinj)) = h_b by
        rw [rename_rename, show proj_b ∘ inj_b = id from funext fun j ↦ by simp [proj_b, inj_b],
          rename_id_apply, hkill]]
      exact (totalDegree_rename_le proj_b _).trans
        (totalDegree_le_of_support_subset (support_rename_killCompl_subset (p := g) hinj))
    have h_hom : (∏ j : Fin (s b), (X j : MvPolynomial (Fin (s b)) F)).IsHomogeneous (s b) := by
      simpa using IsHomogeneous.prod Finset.univ (fun j : Fin (s b) ↦ (X j : MvPolynomial _ F))
        (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_X F j)
    have h_ne : (∏ j : Fin (s b), (X j : MvPolynomial (Fin (s b)) F)) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval (fun _ ↦ (1 : F))) h0; simp at this
    rw [show h_b.totalDegree = s b by
      rw [show h_b = (∏ j : Fin (s b), X j) + (-1) from sub_eq_add_neg _ _,
        totalDegree_add_eq_left_of_totalDegree_lt]
      · exact h_hom.totalDegree h_ne
      · rw [totalDegree_neg, totalDegree_one, h_hom.totalDegree h_ne]; have := hs b; omega] at h_le
    exact h_le

private lemma block_monomial_zero_count {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 0 < k) (s : Fin k → ℕ) (hs : ∀ b : Fin k, 2 ≤ s b) :
    ((Nat.card {x : (Σ b : Fin k, Fin (s b)) → F //
        eval x ((∑ b : Fin k, ∏ j : Fin (s b), X ⟨b, j⟩) - 1) = 0} : ℕ) : ℤ) =
      (Fintype.card F : ℤ) ^ ((∑ b : Fin k, s b) - 1) - (Fintype.card F : ℤ) ^ (k - 1) *
        ∏ b : Fin k,
          ((Fintype.card F : ℤ) ^ (s b - 1) - ((Fintype.card F - 1 : ℕ) : ℤ) ^ (s b - 1)) := by
  classical
  set q := Fintype.card F with hq_def; have hq_gt : 1 < q := Fintype.one_lt_card
  let V := Σ b : Fin k, Fin (s b)
  have hN_card : Fintype.card V = ∑ b, s b := Fintype.card_sigma.trans (by simp)
  have hN_pos : 1 ≤ ∑ b : Fin k, s b := le_trans (by have := hs ⟨0, hk⟩; omega)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hk⟩))
  let f_V : MvPolynomial V F := (∑ b : Fin k, ∏ j : Fin (s b), X ⟨b, j⟩) - 1
  let ψ : AddChar F ℂ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  set N_sol := Nat.card {x : V → F // eval x f_V = 0} with hN_sol_def
  have hblock_sum : ∀ (b : Fin k) {t : F}, t ≠ 0 →
      ∑ y : Fin (s b) → F, ψ (t * ∏ j : Fin (s b), y j) =
        (q : ℂ) * ((q : ℂ) ^ (s b - 1) - ((q - 1 : ℕ) : ℂ) ^ (s b - 1)) := fun b {t} ht ↦ by
    obtain ⟨m, hm⟩ : ∃ m, s b = m + 2 := ⟨s b - 2, by have := hs b; omega⟩
    let eqv_b := Equiv.arrowCongr (finCongr hm.symm) (Equiv.refl F)
    rw [← eqv_b.sum_comp]
    simp_rw [show ∀ y : Fin (m + 2) → F,
        ψ (t * ∏ j : Fin (s b), eqv_b y j) = ψ (t * ∏ j : Fin (m + 2), y j) from fun y ↦
      congrArg (fun u ↦ ψ (t * u)) (((finCongr hm.symm).prod_comp (eqv_b y)).symm.trans
        (Finset.prod_congr rfl fun j _ ↦ by simp [eqv_b]))]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 2) ↦ F)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp_rw [show ∀ y' : Fin (m + 1) → F,
        ∑ y₀ : F, ψ (t * ∏ i : Fin (m + 2), (Fin.consEquiv (fun _ : Fin (m + 2) ↦ F)) (y₀, y') i) =
          if (∏ j : Fin (m + 1), y' j) = 0 then (q : ℂ) else 0 from fun y' ↦ by
      simp_rw [show ∀ y₀ : F,
          t * ∏ i : Fin (m + 2), (Fin.consEquiv (fun _ : Fin (m + 2) ↦ F)) (y₀, y') i =
            y₀ * (t * ∏ j : Fin (m + 1), y' j) from fun y₀ ↦ by
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring]
      have hms := AddChar.sum_mulShift (R' := ℂ) (t * ∏ j : Fin (m + 1), y' j) hψ
      rw [mul_eq_zero, or_iff_right ht, ← hq_def] at hms; rw [hms]; split_ifs <;> simp]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have h_pt := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun y' : Fin (m + 1) → F ↦ (∏ j : Fin (m + 1), y' j) = 0)
    rw [show (Finset.univ.filter fun y' : Fin (m + 1) → F ↦ ¬ (∏ j : Fin (m + 1), y' j) = 0) =
          Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.univ.erase (0 : F) by
        ext; simp [Finset.prod_eq_zero_iff], Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← hq_def] at h_pt
    rw [show (Finset.univ.filter fun y' : Fin (m + 1) → F ↦ (∏ j : Fin (m + 1), y' j) = 0).card =
        q ^ (m + 1) - (q - 1) ^ (m + 1) by omega, hm, show m + 2 - 1 = m + 1 by omega,
      Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) _), Nat.cast_pow, Nat.cast_pow]; ring
  have h_orth : (q : ℂ) * (N_sol : ℂ) = ∑ t : F, ∑ x : V → F, ψ (t * eval x f_V) := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ x : V → F, ∑ t : F, ψ (t * eval x f_V) = if eval x f_V = 0 then (q : ℂ) else 0
      from fun x ↦ by simpa [hq_def] using AddChar.sum_mulShift (R' := ℂ) (eval x f_V) hψ]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; exact_mod_cast (by rw [hN_sol_def, Nat.card_eq_fintype_card, Fintype.card_of_subtype _
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))] :
      N_sol = (Finset.univ.filter fun x : V → F ↦ eval x f_V = 0).card)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at h_orth
  have ht_ne : ∀ t ∈ Finset.univ.erase (0 : F), ∑ x : V → F, ψ (t * eval x f_V) =
      ψ (-t) * ((q : ℂ) ^ k *
        ∏ b : Fin k, ((q : ℂ) ^ (s b - 1) - ((q - 1 : ℕ) : ℂ) ^ (s b - 1))) := fun t ht_mem ↦ by
    rw [← (Equiv.piCurry (fun (b : Fin k) (_ : Fin (s b)) ↦ F)).symm.sum_comp]
    simp_rw [show ∀ y : (b : Fin k) → Fin (s b) → F,
        ψ (t * eval ((Equiv.piCurry (fun (b : Fin k) (_ : Fin (s b)) ↦ F)).symm y) f_V) =
          ψ (-t) * ∏ b : Fin k, ψ (t * ∏ j : Fin (s b), y b j) from fun y ↦ by
      have hev : eval ((Equiv.piCurry (fun (b : Fin k) (_ : Fin (s b)) ↦ F)).symm y) f_V =
          (∑ b : Fin k, ∏ j : Fin (s b), y b j) - 1 := by
        simp only [f_V, map_sub, map_sum, map_prod, eval_X, map_one]; rfl
      rw [hev, mul_sub, mul_one, sub_eq_neg_add, AddChar.map_add_eq_mul, Finset.mul_sum,
        AddChar.map_sum_eq_prod], ← Finset.mul_sum,
      ← Fintype.prod_sum (fun (b : Fin k) (y_b : Fin (s b) → F) ↦ ψ (t * ∏ j : Fin (s b), y_b j))]
    congr 1; simp_rw [hblock_sum _ (Finset.ne_of_mem_erase ht_mem), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ∑ x : V → F, ψ ((0 : F) * eval x f_V) = (q : ℂ) ^ (∑ b : Fin k, s b) by
      simp [hq_def, Fintype.card_pi, hN_card], Finset.sum_congr rfl ht_ne, ← Finset.sum_mul]
    at h_orth
  have hsum_neg : ∑ t ∈ Finset.univ.erase (0 : F), ψ (-t) = -1 := by
    have hψ_ne1 : ψ ≠ 1 := fun h1 ↦ hψ one_ne_zero <| by
      ext y; simp [h1]
    have hall : ∑ t : F, ψ (-t) = 0 := by
      rw [Fintype.sum_equiv (Equiv.neg F) (fun t ↦ ψ (-t)) (fun t ↦ ψ t) (fun _ ↦ by simp)]
      exact AddChar.sum_eq_zero_of_ne_one hψ_ne1
    have hsplit := Finset.add_sum_erase Finset.univ (fun t : F ↦ ψ (-t)) (Finset.mem_univ 0)
    rw [neg_zero, AddChar.map_zero_eq_one, hall] at hsplit; linear_combination hsplit
  rw [hsum_neg, show (q : ℂ) ^ (∑ b : Fin k, s b) = (q : ℂ) * (q : ℂ) ^ ((∑ b : Fin k, s b) - 1)
      by conv_lhs => rw [← Nat.sub_add_cancel hN_pos, pow_succ'],
    show (q : ℂ) ^ k = (q : ℂ) * (q : ℂ) ^ (k - 1)
      by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']] at h_orth
  have h_eq_C : (N_sol : ℂ) = (q : ℂ) ^ ((∑ b : Fin k, s b) - 1) -
      (q : ℂ) ^ (k - 1) * ∏ b : Fin k, ((q : ℂ) ^ (s b - 1) - ((q - 1 : ℕ) : ℂ) ^ (s b - 1)) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (q : ℂ) ≠ 0) (by linear_combination h_orth)
  apply Int.cast_injective (α := ℂ); push_cast; simpa using h_eq_C

private lemma block_monomial_embedded_sharp {F : Type*} [Field F] [Fintype F] {k n : ℕ}
    (hk : 0 < k) (s : Fin k → ℕ) (hs : ∀ b : Fin k, 2 ≤ s b) (hle : (∑ b : Fin k, s b) ≤ n) :
    ∃ f : MvPolynomial (Fin n) F, f.totalDegree = Finset.univ.sup s ∧
      ((Nat.card {x : Fin n → F // eval x f = 0} : ℕ) : ℤ) = (Fintype.card F : ℤ) ^ (n - 1) -
        (Fintype.card F : ℤ) ^ (k + n - (∑ b : Fin k, s b) - 1) *
          ∏ b : Fin k,
            ((Fintype.card F : ℤ) ^ (s b - 1) - ((Fintype.card F - 1 : ℕ) : ℤ) ^ (s b - 1)) := by
  classical
  set q := Fintype.card F with hq_def; let V := Σ b : Fin k, Fin (s b)
  have hN_card : Fintype.card V = ∑ b : Fin k, s b := Fintype.card_sigma.trans (by simp)
  have hN_pos : 1 ≤ ∑ b : Fin k, s b := le_trans (by have := hs ⟨0, hk⟩; omega)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hk⟩))
  let f_V : MvPolynomial V F := (∑ b : Fin k, ∏ j : Fin (s b), X ⟨b, j⟩) - 1
  have hfV_deg : f_V.totalDegree = Finset.univ.sup s := block_monomial_totalDegree s hs
  let eqv_dom : V ⊕ Fin (n - ∑ b : Fin k, s b) ≃ Fin n :=
    (Equiv.sumCongr (Fintype.equivFin V) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let emb : V → Fin n := eqv_dom ∘ Sum.inl; set f_n : MvPolynomial (Fin n) F := rename emb f_V
  have hfn_deg : f_n.totalDegree = Finset.univ.sup s := by
    apply le_antisymm ((totalDegree_rename_le emb f_V).trans hfV_deg.le)
    let retr : Fin n → V :=
      Sum.elim id (fun _ ↦ ⟨⟨0, hk⟩, ⟨0, by have := hs ⟨0, hk⟩; omega⟩⟩) ∘ eqv_dom.symm
    rw [← hfV_deg, ← show (rename retr f_n).totalDegree = f_V.totalDegree by
      rw [rename_rename,
        show retr ∘ emb = id from funext fun v ↦ by simp [retr, emb], rename_id_apply]]
    exact totalDegree_rename_le retr f_n
  have hfn_card : Nat.card {x : Fin n → F // eval x f_n = 0} =
      Nat.card {y : V → F // eval y f_V = 0} * q ^ (n - ∑ b : Fin k, s b) := by
    let eqv_sol : {x : Fin n → F // eval x f_n = 0} ≃
        {y : V → F // eval y f_V = 0} × (Fin (n - ∑ b : Fin k, s b) → F) :=
      { toFun := fun ⟨x, hx⟩ ↦
          (⟨x ∘ emb, by simpa [f_n, eval_rename] using hx⟩, x ∘ eqv_dom ∘ Sum.inr)
        invFun := fun ⟨⟨y, hy⟩, z⟩ ↦ ⟨Sum.elim y z ∘ eqv_dom.symm, by
          have hcomp : ((Sum.elim y z ∘ eqv_dom.symm) ∘ emb) = y := by ext v; simp [emb]
          simpa [f_n, eval_rename, hcomp] using hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
          ext i; obtain ⟨v | u, rfl⟩ := eqv_dom.surjective i <;> simp [emb]
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext v <;> simp [emb] }
    rw [Nat.card_congr eqv_sol, Nat.card_prod]; congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← hq_def]
  refine ⟨f_n, hfn_deg, ?_⟩
  rw [hfn_card, Nat.cast_mul, Nat.cast_pow, block_monomial_zero_count hk s hs, ← hq_def, sub_mul,
    ← pow_add, show (∑ b : Fin k, s b) - 1 + (n - ∑ b : Fin k, s b) = n - 1 by omega]
  congr 1
  rw [mul_right_comm, ← pow_add,
    show k - 1 + (n - ∑ b : Fin k, s b) = k + n - (∑ b : Fin k, s b) - 1 by omega]

/-- **Sharpness of the Ax–Katz exponent across all `(q, d, n)`.** For every finite field `F` and
positive integers `d, n`, there exists an `n`-variable polynomial `f` over `F` of total degree `d`
whose affine zero count is not divisible by `Fintype.card F ^ (Nat.axKatzExponent n d d + 1)`. -/
theorem exists_totalDegree_eq_and_not_card_pow_succ_dvd
    (F : Type*) [Field F] [Fintype F] {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ∃ f : MvPolynomial (Fin n) F, f.totalDegree = d ∧
      ¬ (Fintype.card F ^ (Nat.axKatzExponent n d d + 1) ∣
        Nat.card {x : Fin n → F // eval x f = 0}) := by
  classical
  set q := Fintype.card F with hq_def; have hq_gt : 1 < q := Fintype.one_lt_card
  rcases le_or_gt n d with hnd | hdn
  · obtain ⟨f, hf_deg, hf_card⟩ :=
      exists_totalDegree_eq_and_card_zero_eq_one (F := F) hd hn hnd
    refine ⟨f, hf_deg, ?_⟩; rw [Nat.axKatzExponent_of_le hnd, zero_add, pow_one, hf_card]
    exact Nat.not_dvd_of_pos_of_lt zero_lt_one hq_gt
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · subst hd1; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨X 0, totalDegree_X _, ?_⟩
    rw [show Nat.axKatzExponent (m + 1) 1 1 = m by
      rw [Nat.axKatzExponent_of_pos zero_lt_one, Nat.add_sub_cancel, Nat.div_one,
        Nat.add_sub_cancel]]
    have hequiv : {x : Fin (m + 1) → F // eval x (X 0) = 0} ≃ (Fin m → F) :=
      { toFun := fun x ↦ Fin.tail x.1, invFun := fun y ↦ ⟨Fin.cons 0 y, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          simp only [eval_X] at hx; simpa [hx] using Fin.cons_self_tail x
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos (by omega) m)
      (Nat.pow_lt_pow_right hq_gt (Nat.lt_succ_self m))
  set μ := Nat.axKatzExponent n d d
  have hμ_eq : μ = (n - 1) / d := by
    change Nat.axKatzExponent n d d = (n - 1) / d
    rw [Nat.axKatzExponent_of_pos hd, show n - d + d - 1 = n - 1 by omega]
  have hμ_pos : 1 ≤ μ := by rw [hμ_eq]; exact Nat.div_pos (by omega) hd
  set ρ := n - μ * d
  have hρ_bounds : 1 ≤ ρ ∧ ρ ≤ d := by
    have hdiv := Nat.div_add_mod (n - 1) d; have := Nat.mod_lt (n - 1) hd
    rw [← hμ_eq, mul_comm] at hdiv; omega
  have hn_decomp : μ * d + ρ = n := by omega
  have hn1_ge : μ + 1 ≤ n - 1 := by
    have : 2 * μ ≤ μ * d := by nlinarith
    omega
  have hfinish : ∀ {k : ℕ} (hk : 0 < k) (s : Fin k → ℕ), (∀ b, 2 ≤ s b) →
      Finset.univ.sup s = d → (∑ b, s b) ≤ n → k + n - (∑ b, s b) - 1 = μ →
      ∃ f : MvPolynomial (Fin n) F, f.totalDegree = d ∧
        ¬ (q ^ (μ + 1) ∣ Nat.card {x : Fin n → F // eval x f = 0}) := by
    intro k hk s hs hsup hle hexp
    obtain ⟨f, hf_deg, hf_card⟩ := block_monomial_embedded_sharp (F := F) hk s hs hle
    refine ⟨f, hf_deg.trans hsup, fun hdvd ↦ ?_⟩
    have hcop : IsCoprime (q : ℤ)
        (∏ b : Fin k, ((q : ℤ) ^ (s b - 1) - ((q - 1 : ℕ) : ℤ) ^ (s b - 1))) :=
      IsCoprime.prod_right fun b _ ↦ by
        have hsb : 1 ≤ s b - 1 := by have := hs b; omega
        rw [show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
        obtain ⟨c_dvd, hc_dvd⟩ : (q : ℤ) ∣ ((q : ℤ) - 1) ^ (s b - 1) - (-1 : ℤ) ^ (s b - 1) := by
          simpa using sub_dvd_pow_sub_pow ((q : ℤ) - 1) (-1 : ℤ) (s b - 1)
        obtain ⟨t_pow, ht_pow⟩ : (q : ℤ) ∣ (q : ℤ) ^ (s b - 1) := dvd_pow_self _ (by omega)
        refine ⟨(-1 : ℤ) ^ (s b - 1) * (t_pow - c_dvd), -((-1 : ℤ) ^ (s b - 1)), ?_⟩
        have h1 : ((-1 : ℤ) ^ (s b - 1)) * (-1 : ℤ) ^ (s b - 1) = 1 := by
          rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
        linear_combination (-1 : ℤ) ^ (s b - 1) * (hc_dvd - ht_pow) + h1
    have hdvd_Z : (q : ℤ) ^ (μ + 1) ∣ ((Nat.card {x : Fin n → F // eval x f = 0} : ℕ) : ℤ) := by
      exact_mod_cast hdvd
    rw [hf_card, ← hq_def, hexp] at hdvd_Z
    have hdvd_term : (q : ℤ) ^ (μ + 1) ∣
        (q : ℤ) ^ μ * ∏ b : Fin k, ((q : ℤ) ^ (s b - 1) - ((q - 1 : ℕ) : ℤ) ^ (s b - 1)) := by
      have := dvd_sub (pow_dvd_pow (q : ℤ) hn1_ge) hdvd_Z; rwa [sub_sub_cancel] at this
    rw [pow_succ] at hdvd_term
    have hq_dvd_P :=
      (mul_dvd_mul_iff_left (pow_ne_zero μ (Nat.cast_ne_zero.mpr (by omega)))).mp hdvd_term
    rcases Int.isUnit_iff.mp (hcop.isUnit_of_dvd' dvd_rfl hq_dvd_P) with h1 | h1 <;> omega
  rcases eq_or_lt_of_le hρ_bounds.1 with hρ1 | hρ2
  · have hsum_d : (∑ _b : Fin μ, d) = μ * d := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hfinish hμ_pos (fun _ ↦ d) (fun _ ↦ hd2)
      (le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
        (Finset.le_sup (f := fun _ : Fin μ ↦ d) (Finset.mem_univ ⟨0, hμ_pos⟩)))
      (by rw [hsum_d]; omega) (by rw [hsum_d]; omega)
  · let s : Fin (μ + 1) → ℕ := Fin.snoc (fun _ : Fin μ ↦ d) ρ
    have hsum_s : (∑ b : Fin (μ + 1), s b) = n := by
      rw [Fin.sum_univ_castSucc]; simp [s, hn_decomp]
    refine hfinish (Nat.succ_pos μ) s
      (Fin.lastCases (by dsimp only [s]; rw [Fin.snoc_last]; exact hρ2)
        (fun _ ↦ by dsimp only [s]; rw [Fin.snoc_castSucc]; exact hd2))
      (le_antisymm
        (Finset.sup_le (Fin.lastCases (by simp [s, hρ_bounds.2]) (fun _ _ ↦ by simp [s])))
        (by have hsb0 : s (Fin.castSucc ⟨0, hμ_pos⟩) = d := Fin.snoc_castSucc _ _ _
            exact hsb0 ▸ Finset.le_sup (f := s) (Finset.mem_univ (Fin.castSucc ⟨0, hμ_pos⟩))))
      hsum_s.le (by rw [hsum_s]; omega)
end Sharpness
end MvPolynomial
