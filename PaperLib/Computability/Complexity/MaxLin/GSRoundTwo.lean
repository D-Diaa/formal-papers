module

public import PaperLib.Computability.Complexity.MaxLin.GSFiber

/-!
# Global Maximality of Constructive Round-2 for the GS Tower

This module proves the full inductive invariant and global maximality theorem
`PaperLib.Computability.gsRoundTwoLoop_spec` for the constructive Pohst–Zassenhaus Round-2
maximal-order loop defined in `GSFiber`.

## Main results

* `PaperLib.Computability.gsRoundTwoLoop_spec`: starting from the initial order of a level-`m`
  second Garcia–Stichtenoth tower (`4 ≤ Q`, `|E| = Q ^ 2`), `gsRoundTwoLoop` outputs a maximal
  `E[X]`-order basis `v_max : Fin D → K` (`h_max.orderSubalgebra = integralClosure E[X] K`) with
  `-ord_{P_∞}(v_max i) ≤ 2 * D ^ 3`, exact splitting-point evaluations on `pts`, and exact uniformly
  shifted Laurent series at `P_∞` modulo `t ^ N`.

## References

* Henri Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer, 1993,
  Section 6.1 (Algorithm 6.1.8).
* Michael Pohst and Hans Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University
  Press, 1989, Chapter 6.
* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Polynomial Matrix TauCeti PaperLib.FieldTheory PaperLib.PowerSeries PaperLib.RingTheory
open PaperLib.Computability.Complexity.MaxLin
open scoped BigOperators

namespace PaperLib.Computability

section RoundTwoLoop

private theorem local_maximality_preserved {E K : Type*} [Field E] [Field K]
    [Algebra E[X] K]
    {A A' : Subalgebra E[X] K} (hle : A ≤ A')
    {α β : E} (hne : β ≠ α)
    (hstep : ∀ z ∈ A', algebraMap E[X] K (X - C α) * z ∈ A)
    (hloc : ∀ y ∈ integralClosure E[X] K, ∀ e : ℕ,
      algebraMap E[X] K ((X - C β) ^ e) * y ∈ A → y ∈ A) :
    ∀ y ∈ integralClosure E[X] K, ∀ e : ℕ,
      algebraMap E[X] K ((X - C β) ^ e) * y ∈ A' → y ∈ A' := by
  intro y hy e hmem
  have hcop1 : IsCoprime (X - C β) (X - C α) := by
    refine ⟨C (α - β)⁻¹, -C (α - β)⁻¹, ?_⟩
    have hne' : α - β ≠ 0 := sub_ne_zero.mpr hne.symm
    have h1 : C (α - β)⁻¹ * (X - C β) + -C (α - β)⁻¹ * (X - C α) =
        C ((α - β)⁻¹ * (α - β)) := by
      simp only [map_mul, map_sub]; ring
    rw [h1, inv_mul_cancel₀ hne', map_one]
  have hcop : IsCoprime ((X - C β) ^ e) (X - C α) := hcop1.pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have hαy_int : algebraMap E[X] K (X - C α) * y ∈ integralClosure E[X] K :=
    mul_mem (algebraMap_mem _ _) hy
  have hαy_in_A : algebraMap E[X] K (X - C α) * y ∈ A := by
    refine hloc _ hαy_int e ?_
    have heq : algebraMap E[X] K ((X - C β) ^ e) * (algebraMap E[X] K (X - C α) * y) =
        algebraMap E[X] K (X - C α) * (algebraMap E[X] K ((X - C β) ^ e) * y) := by ring
    rw [heq]
    exact hstep _ hmem
  have hcomb : y = algebraMap E[X] K u * (algebraMap E[X] K ((X - C β) ^ e) * y) +
      algebraMap E[X] K v * (algebraMap E[X] K (X - C α) * y) := by
    have hmap := congrArg (algebraMap E[X] K) huv
    rw [map_add, map_mul, map_mul, map_one] at hmap
    calc y = 1 * y := (one_mul y).symm
      _ = (algebraMap E[X] K u * algebraMap E[X] K ((X - C β) ^ e) +
            algebraMap E[X] K v * algebraMap E[X] K (X - C α)) * y := by rw [hmap]
      _ = _ := by ring
  rw [hcomb]
  exact add_mem (mul_mem (algebraMap_mem A' u) hmem) (mul_mem (algebraMap_mem A' v) (hle hαy_in_A))

private theorem ord_inv_last_eq_one {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    (h.inftyPlace (by omega) hcard).ord (x (Fin.last m))⁻¹ = 1 := by
  rw [(h.inftyPlace (by omega) hcard).ord_inv]
  have h1 : (h.inftyPlace (by omega) hcard).ord (x (Fin.last m)) = -1 := by
    simpa [Fin.val_last] using h.ord_inftyPlace (by omega) hcard (Fin.last m)
  rw [h1]; norm_num

/-- Inductive invariant threaded through the constructive Pohst–Zassenhaus Round-2 loop. -/
private structure RoundTwoInv {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K]
    [Algebra E K] {Q m L N L_pole B_pot : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    (pts : List (List E)) (processed : List E) (st : RoundTwoState E) where
  v : Fin (Q ^ m) → K
  T : Fin (Q ^ m) → Fin (Q ^ m) → Fin (Q ^ m) → E[X]
  hbas : let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h; IsOrderBasis (E := E) v T
  dMax : ℕ
  hdegT : ∀ i j k : Fin (Q ^ m), (T i j k).natDegree ≤ dMax
  hpot : dMax + (discPoly T).natDegree / 2 ≤ B_pot
  hdisc_dvd : ∃ M : ℕ, discPoly T ∣ (X ^ Q + X) ^ M
  hpole : ∀ i : Fin (Q ^ m), -(L_pole : ℤ) ≤ (h.inftyPlace (by omega) hcard).ord (v i)
  hTL_shape : TensorShape (Q ^ m) L st.1
  hTL_eq : ∀ i j k : Fin (Q ^ m),
    listToPoly (((st.1.getD i.val []).getD j.val []).getD k.val []) = T i j k
  heval_dims : MatDims (Q ^ m) pts.length st.2.1
  hv_int_pts : ∀ (α_pt : Fin (m + 1) → E) (hα : α_pt ∈ gsPoints E Q m) (i : Fin (Q ^ m)),
    v i ∈ (h.gsPlace (by omega) hcard hα).integers
  heval_eq : ∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E)
    (hα : α_pt ∈ gsPoints E Q m), pts.getD idx [] = List.ofFn α_pt →
    ∀ i : Fin (Q ^ m), matGet st.2.1 i.val idx =
      h.gsEval (by omega) hcard hα ⟨v i, hv_int_pts α_pt hα i⟩
  hser_dims : MatDims (Q ^ m) N st.2.2
  hser_eq :
    let Pinf := h.inftyPlace (by omega) hcard
    let hdeg : Pinf.degree = 1 := h.degree_inftyPlace (by omega) hcard
    let t_unif : K := (x (Fin.last m))⁻¹
    let ht : Pinf.ord t_unif = 1 := ord_inv_last_eq_one hQ hcard h
    ∀ (i : Fin (Q ^ m)) (k : ℕ), k < N →
      (st.2.2.getD i.val []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ L_pole * v i)
  hloc_max :
    let _ := gsRatFuncAlgebra h
    let _ := gsPolyAlgebra h
    ∀ β ∈ processed, ∀ y ∈ integralClosure E[X] K, ∀ e : ℕ,
      algebraMap E[X] K ((X - C β) ^ e) * y ∈ hbas.orderSubalgebra → y ∈ hbas.orderSubalgebra

private def RoundTwoInv.castState {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K]
    [Algebra E K] {Q m L N L_pole B_pot : ℕ} {hQ : 4 ≤ Q} {hcard : Fintype.card E = Q ^ 2}
    {x : Fin (m + 1) → K} {h : IsGSTower E Q m x} {pts : List (List E)} {processed : List E}
    {st st' : RoundTwoState E} (hEq : st = st')
    (inv : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts processed st) :
    RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts processed st' :=
  { inv with
    hTL_shape := hEq ▸ inv.hTL_shape
    hTL_eq := hEq ▸ inv.hTL_eq
    heval_dims := hEq ▸ inv.heval_dims
    heval_eq := hEq ▸ inv.heval_eq
    hser_dims := hEq ▸ inv.hser_dims
    hser_eq := hEq ▸ inv.hser_eq }

private def RoundTwoInv.castProcessed {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K]
    [Algebra E K] {Q m L N L_pole B_pot : ℕ} {hQ : 4 ≤ Q} {hcard : Fintype.card E = Q ^ 2}
    {x : Fin (m + 1) → K} {h : IsGSTower E Q m x} {pts : List (List E)}
    {processed processed' : List E} {st : RoundTwoState E} (hEq : processed = processed')
    (inv : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts processed st) :
    RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts processed' st :=
  { inv with
    hloc_max := hEq ▸ inv.hloc_max }

/-- **Single Round-2 Step Invariant:** preserves `RoundTwoInv` and either terminates at a locally
maximal order at `α` (when `multiplierBasis` is empty) or drops `(discPoly T).natDegree` by at
least `2`. -/
private theorem gsRoundTwoStep_spec {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K]
    [Algebra E K] {Q m L N L_pole B_pot : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    (hL : B_pot + 1 < L) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    {pts : List (List E)} {pts0 : List E}
    (hpts0 : ∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E),
      pts.getD idx [] = List.ofFn α_pt → pts0.getD idx 0 = α_pt 0)
    {s0 : List E} {α : E} (hαV : α ^ Q + α = 0)
    {processed : List E} (hα_not_mem : α ∉ processed)
    {st : RoundTwoState E} (inv : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts processed st) :
    let Pinf := h.inftyPlace (by omega) hcard
    let hdeg : Pinf.degree = 1 := h.degree_inftyPlace (by omega) hcard
    let t_unif : K := (x (Fin.last m))⁻¹
    let ht : Pinf.ord t_unif = 1 := by
      rw [Pinf.ord_inv]
      have h1 : Pinf.ord (x (Fin.last m)) = -1 := by
        simpa [Pinf, Fin.val_last] using h.ord_inftyPlace (by omega) hcard (Fin.last m)
      rw [h1]; norm_num
    let D := Q ^ m
    (∀ k < N, s0.getD k 0 = Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ D * x 0)) →
    Pinf.laurentCoeff hdeg ht 0 (t_unif ^ D * x 0) = 1 →
    let st' := gsRoundTwoStep D L N (Fintype.card E) pts.length pts0 α (gsInvLinSer N D s0 α) st
    ∃ inv' : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts processed st',
      (((multiplierBasis D (Fintype.card E) α st.1).isEmpty = true ∧ st' = st ∧
          inv'.T = inv.T ∧
          let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h
          multiplierOrder inv.hbas α = inv.hbas.orderSubalgebra) ∨
        ((discPoly inv'.T).natDegree + 2 ≤ (discPoly inv.T).natDegree)) := by
  intro Pinf hdeg t_unif ht D hs0 hs0_const
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  have ⟨_, _, _⟩ := gsIsScalarTower_poly_ratFunc h
  have ⟨_, _, _⟩ := gsTower_finiteDimensional_and_separable (by omega) hcard h
  set U := multiplierBasis D (Fintype.card E) α st.1
  obtain ⟨N_sub, hN_iff, hU_len, hU_li, hU_mem, hU_span⟩ :=
    multiplierBasis_spec inv.hbas α inv.hTL_eq
  by_cases hU_empty : U.isEmpty
  · have hst' : gsRoundTwoStep D L N (Fintype.card E) pts.length pts0 α (gsInvLinSer N D s0 α) st =
        st := gsRoundTwoStep_of_isEmpty hU_empty
    have hU_nil : U = [] := List.isEmpty_iff.mp hU_empty
    have hbot : multiplierSubspace inv.T α N_sub = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      obtain ⟨c, hc⟩ := hU_span u hu
      ext j
      rw [hc j, Pi.zero_apply]
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hlen0 : (multiplierBasis (Q ^ m) (Fintype.card E) α st.1).length = 0 := by
        change U.length = 0; rw [hU_nil]; rfl
      have hlt : idx.val < 0 := by rw [← hlen0]; exact idx.isLt
      exact absurd hlt (Nat.not_lt_zero _)
    have hmult_eq := multiplierOrder_eq_of_multiplierSubspace_eq_bot inv.hbas α N_sub hN_iff hbot
    exact ⟨inv.castState hst'.symm, Or.inl ⟨hU_empty, hst', rfl, hmult_eq⟩⟩
  · -- Nonempty `U`: perform the Round-2 basis update!
    have hU_pos : 0 < U.length := by
      cases hU : U with
      | nil => simp [hU] at hU_empty
      | cons _ _ => simp
    have hst' : gsRoundTwoStep D L N (Fintype.card E) pts.length pts0 α (gsInvLinSer N D s0 α) st =
        let ext := extendToBasis D U
        let r := ext.1; let M := ext.2; let Minv := invertMatrix D M
        let tildeT := tensorChangeBasis D L M Minv st.1
        (tensorScaleAt D L r α tildeT,
          (evalMatUpdate D r pts.length α pts0 M st.2.1,
            serMatUpdate D N r (gsInvLinSer N D s0 α) M st.2.2)) :=
      gsRoundTwoStep_of_not_isEmpty (Bool.eq_false_iff.mpr hU_empty)
    have hU_dim : MatDims U.length D U := ⟨rfl, hU_len⟩
    obtain ⟨hr_le, hM_dim, hM_unit, hM_top, hM_span⟩ := extendToBasis_spec hU_dim
    set ext := extendToBasis D U
    set r := ext.1
    set M := ext.2
    set Minv := invertMatrix D M
    obtain ⟨hMinv_dim, hMM, hMM'⟩ := invertMatrix_spec hM_dim hM_unit
    let MM := listToMatrix D D M
    let MMinv := listToMatrix D D Minv
    -- Show `1 ≤ r` (since `U` has a linearly independent nonzero vector!).
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      obtain ⟨coeff, hcoeff0, hcomb⟩ := hM_span ⟨0, hU_pos⟩
      have hvec0 : (fun j : Fin D => (U.get ⟨0, hU_pos⟩).getD j.val 0) = 0 := by
        ext j
        have hj := hcomb j
        simp only [matGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hU_pos,
          Option.getD_some, List.get_eq_getElem] at hj ⊢
        rw [hj]
        exact Finset.sum_eq_zero fun i _ => by rw [hcoeff0 i (by omega), zero_mul]
      exact hU_li.ne_zero ⟨0, hU_pos⟩ hvec0
    -- Verify `hrows` and `hspanU` for `RoundTwoUpdate.updateBasis`!
    have hrows : ∀ i : Fin D, i.val < r → MM i ∈ multiplierSubspace inv.T α N_sub := by
      intro i hi
      obtain ⟨coeff, hcoeff⟩ := hM_top i hi
      have hEq : MM i = ∑ k : Fin U.length,
          coeff k • fun j : Fin D => (U.get k).getD j.val 0 := by
        ext j
        change listToMatrix D D M i j = _
        rw [hcoeff j, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, matGet_eq_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem k.isLt, Option.getD_some, List.get_eq_getElem]
      rw [hEq]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (hU_mem (U.get k) (List.get_mem _ _))
    have hspanU : ∀ u ∈ multiplierSubspace inv.T α N_sub, ∀ i : Fin D, r ≤ i.val →
        ∑ l : Fin D, u l * MMinv l i = 0 := by
      intro u hu i hi
      obtain ⟨cU, hcU⟩ := hU_span u hu
      have hu_in_top : ∃ d : Fin D → E, (∀ a : Fin D, r ≤ a.val → d a = 0) ∧
          ∀ l : Fin D, u l = ∑ a : Fin D, d a * MM a l := by
        choose coeffA hcoeffA0 hcoeffA using hM_span
        refine ⟨fun a => ∑ k : Fin U.length, cU k * coeffA k a, fun a ha =>
          Finset.sum_eq_zero fun k _ => by rw [hcoeffA0 k a ha, mul_zero], fun l => ?_⟩
        rw [hcU l]
        calc ∑ k : Fin U.length, cU k * (U.get k).getD l.val 0
            = ∑ k : Fin U.length, cU k * ∑ a : Fin D, coeffA k a * MM a l := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              simpa [matGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt,
                List.get_eq_getElem] using hcoeffA k l
          _ = ∑ a : Fin D, (∑ k : Fin U.length, cU k * coeffA k a) * MM a l := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
      obtain ⟨d, hd0, hdu⟩ := hu_in_top
      calc ∑ l : Fin D, u l * MMinv l i
          = ∑ l : Fin D, (∑ a : Fin D, d a * MM a l) * MMinv l i :=
            Finset.sum_congr rfl fun l _ => by rw [hdu l]
        _ = ∑ a : Fin D, d a * ∑ l : Fin D, MM a l * MMinv l i := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ a : Fin D, d a * (1 : Matrix (Fin D) (Fin D) E) a i := by
            refine Finset.sum_congr rfl fun a _ => by
              have := congrFun (congrFun hMM a) i
              simpa [Matrix.mul_apply] using congrArg (d a * ·) this
        _ = d i := by simp [Matrix.one_apply]
        _ = 0 := hd0 i hi
    -- Invoke `RoundTwoUpdate.updateBasis`!
    obtain ⟨T', hbas', hrel', hdisc_eq, hdisc_deg, hdisc_dvd'⟩ :=
      updateBasis inv.hbas α N_sub hN_iff r hr_le MM MMinv hMM hMM' hrows hspanU
    let π : E[X] := X - C α
    let v' : Fin D → K := fun i =>
      (if i.val < r then (algebraMap E[X] K π)⁻¹ else 1) *
        ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l
    have halg_pi : algebraMap E[X] K π = x 0 - algebraMap E K α := by
      simp only [π, map_sub]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] K,
        gsPolyAlgebra_algebraMap h X, gsPolyAlgHom_X h]
    -- Verify `tensorChangeBasis` + `tensorScaleAt`!
    have hdMax_lt : inv.dMax < L := by have := inv.hpot; omega
    have hdMax1_lt : inv.dMax + 1 < L := by have := inv.hpot; omega
    obtain ⟨htilde_shape, htilde_deg, htilde_eq⟩ :=
      tensorChangeBasis_spec hdMax_lt inv.hTL_eq inv.hdegT
    obtain ⟨hT'_shape, hT'_deg, hT'_eq⟩ :=
      tensorScaleAt_spec hdMax1_lt α htilde_shape htilde_eq htilde_deg hrel'
    -- Verify potential function & discriminant divisibility!
    have hpot' : (inv.dMax + 1) + (discPoly T').natDegree / 2 ≤ B_pot := by
      have := inv.hpot
      omega
    have hdisc_dvd_all : ∃ M : ℕ, discPoly T' ∣ (X ^ Q + X) ^ M := by
      obtain ⟨M0, hM0⟩ := inv.hdisc_dvd
      exact ⟨M0, hdisc_dvd'.trans hM0⟩
    -- Verify `(x 0 - α)⁻¹` series & pole bound at `P_∞`!
    obtain ⟨hne_sub, hinv_int, hord_inv, hinv_ag⟩ :=
      gsInvLinSer_spec (by omega) hcard h α hs0 hs0_const
    have hpole' : ∀ i : Fin D, -(L_pole : ℤ) ≤ Pinf.ord (v' i) := by
      intro i
      have hlin_pole : -(L_pole : ℤ) ≤
        Pinf.ord (∑ l : Fin D, algebraMap E K (MM i l) * inv.v l) := by
        by_cases hsum0 : ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l = 0
        · rw [hsum0, Pinf.ord_zero]; omega
        · have hval : Pinf.valuation (∑ l : Fin D, algebraMap E K (MM i l) * inv.v l) ≤
              WithZero.exp (L_pole : ℤ) := by
            refine Valuation.map_sum_le Pinf.valuation fun l _ => ?_
            by_cases hc : MM i l = 0
            · simp [hc]
            · by_cases hv : inv.v l = 0
              · simp [hv]
              · have hcK : algebraMap E K (MM i l) ≠ 0 :=
                  (map_ne_zero_iff _ (algebraMap E K).injective).mpr hc
                rw [map_mul, Place.valuation_eq_exp_neg_ord _ hcK, Place.ord_algebraMap Pinf _,
                  neg_zero, WithZero.exp_zero, one_mul,
                  Place.valuation_eq_exp_neg_ord _ hv, WithZero.exp_le_exp]
                linarith [inv.hpole l]
          rw [Place.valuation_eq_exp_neg_ord _ hsum0, WithZero.exp_le_exp] at hval
          linarith
      dsimp only [v']
      rw [halg_pi]
      split_ifs with hi
      · by_cases hsum0 : ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l = 0
        · simp [hsum0]
        · rw [Pinf.ord_mul (inv_ne_zero hne_sub) hsum0, hord_inv]
          omega
      · simpa using hlin_pole
    -- Verify splitting-point integrality and `evalMatUpdate`!
    have hv'_int_pts : ∀ (α_pt : Fin (m + 1) → E) (hα : α_pt ∈ gsPoints E Q m) (i : Fin D),
        v' i ∈ (h.gsPlace (by omega) hcard hα).integers := by
      intro α_pt hα i
      let P := h.gsPlace (by omega) hcard hα
      have hlin_int : ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l ∈ P.integers :=
        sum_mem fun l _ => mul_mem (P.algebraMap_mem_integers _) (inv.hv_int_pts α_pt hα l)
      dsimp only [v']
      rw [halg_pi]
      split_ifs with hi
      · have hsub_int : x 0 - algebraMap E K α ∈ P.integers :=
          sub_mem (h.coord_mem_integers_gsPlace (by omega) hcard hα 0) (P.algebraMap_mem_integers α)
        have hα0_ne : α_pt 0 - α ≠ 0 := by
          have hΩ := (mem_gsPoints_iff.mp hα).1
          rw [mem_gsOmega_iff] at hΩ
          intro h0
          have heq : α_pt 0 = α := sub_eq_zero.mp h0
          exact hΩ (heq ▸ hαV)
        have hev_sub : h.gsEval (by omega) hcard hα ⟨x 0 - algebraMap E K α, hsub_int⟩ =
            α_pt 0 - α := by
          have hsub_eq : (⟨x 0 - algebraMap E K α, hsub_int⟩ : P.integers) =
              ⟨x 0, h.coord_mem_integers_gsPlace (by omega) hcard hα 0⟩ -
                algebraMap E P.integers α := by apply Subtype.ext; rfl
          rw [hsub_eq, map_sub, h.gsEval_coord (by omega) hcard hα 0, AlgHom.commutes]
          rfl
        have hord_sub : P.ord (x 0 - algebraMap E K α) = 0 := by
          have hnot_pos : ¬ (0 < P.ord (x 0 - algebraMap E K α)) := by
            rw [← h.gsEval_eq_zero_iff_ord_pos (by omega) hcard hα ⟨_, hsub_int⟩ hne_sub, hev_sub]
            exact hα0_ne
          have hnn := P.mem_integers_iff_ord_nonneg.mp hsub_int
          omega
        have hinv_P : (x 0 - algebraMap E K α)⁻¹ ∈ P.integers :=
          P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv, hord_sub]; norm_num)
        exact mul_mem hinv_P hlin_int
      · simpa using hlin_int
    have heval'_dims : MatDims D pts.length (evalMatUpdate D r pts.length α pts0 M st.2.1) :=
      matDims_evalMatUpdate D r pts.length α pts0 M st.2.1
    have heval'_eq : ∀ (idx : ℕ) (hidx : idx < pts.length) (α_pt : Fin (m + 1) → E)
        (hα : α_pt ∈ gsPoints E Q m), pts.getD idx [] = List.ofFn α_pt →
        ∀ i : Fin D, matGet (evalMatUpdate D r pts.length α pts0 M st.2.1) i.val idx =
          h.gsEval (by omega) hcard hα ⟨v' i, hv'_int_pts α_pt hα i⟩ := by
      intro idx hidx α_pt hα hpts_idx i
      let P := h.gsPlace (by omega) hcard hα
      have hpts0_idx : pts0.getD idx 0 = α_pt 0 := hpts0 idx hidx α_pt hpts_idx
      have hlin_int : ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l ∈ P.integers :=
        sum_mem fun l _ => mul_mem (P.algebraMap_mem_integers _) (inv.hv_int_pts α_pt hα l)
      have hlin_eval : h.gsEval (by omega) hcard hα ⟨_, hlin_int⟩ =
          ∑ l : Fin D, MM i l * matGet st.2.1 l.val idx := by
        have hsub : (⟨∑ l : Fin D, algebraMap E K (MM i l) * inv.v l, hlin_int⟩ : P.integers) =
            ∑ l : Fin D, algebraMap E P.integers (MM i l) *
              ⟨inv.v l, inv.hv_int_pts α_pt hα l⟩ := by
          apply Subtype.ext; push_cast; rfl
        rw [hsub, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, AlgHom.commutes, inv.heval_eq idx hidx α_pt hα hpts_idx l]
        rfl
      have hget_eval : matGet (evalMatUpdate D r pts.length α pts0 M st.2.1) i.val idx =
          (if i.val < r then (pts0.getD idx 0 - α)⁻¹ else 1) *
            ((List.range D).map fun l => matGet M i.val l * matGet st.2.1 l idx).sum := by
        have hrow : (evalMatUpdate D r pts.length α pts0 M st.2.1).getD i.val [] =
            (List.range pts.length).map fun idx' =>
              (if i.val < r then (pts0.getD idx' 0 - α)⁻¹ else 1) *
                ((List.range D).map fun l => matGet M i.val l * matGet st.2.1 l idx').sum :=
          getD_evalMatUpdate D r pts.length α pts0 M st.2.1 i.isLt
        change ((evalMatUpdate D r pts.length α pts0 M st.2.1).getD i.val []).getD idx 0 = _
        rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
          Option.map_some, Option.getD_some]
      rw [hget_eval, hpts0_idx, list_sum_range_eq_fin]
      change (if i.val < r then (α_pt 0 - α)⁻¹ else 1) *
          (∑ l : Fin D, MM i l * matGet st.2.1 l.val idx) = _
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceIte]
        have hsub_int : x 0 - algebraMap E K α ∈ P.integers :=
          sub_mem (h.coord_mem_integers_gsPlace (by omega) hcard hα 0) (P.algebraMap_mem_integers α)
        have hα0_ne : α_pt 0 - α ≠ 0 := by
          have hΩ := (mem_gsPoints_iff.mp hα).1
          rw [mem_gsOmega_iff] at hΩ
          intro h0; exact hΩ ((sub_eq_zero.mp h0) ▸ hαV)
        have hev_sub : h.gsEval (by omega) hcard hα ⟨x 0 - algebraMap E K α, hsub_int⟩ =
            α_pt 0 - α := by
          have hsub_eq : (⟨x 0 - algebraMap E K α, hsub_int⟩ : P.integers) =
              ⟨x 0, h.coord_mem_integers_gsPlace (by omega) hcard hα 0⟩ -
                algebraMap E P.integers α := by apply Subtype.ext; rfl
          rw [hsub_eq, map_sub, h.gsEval_coord (by omega) hcard hα 0, AlgHom.commutes]; rfl
        have hord_sub : P.ord (x 0 - algebraMap E K α) = 0 := by
          have hnot_pos : ¬ (0 < P.ord (x 0 - algebraMap E K α)) := by
            rw [← h.gsEval_eq_zero_iff_ord_pos (by omega) hcard hα ⟨_, hsub_int⟩ hne_sub, hev_sub]
            exact hα0_ne
          have hnn := P.mem_integers_iff_ord_nonneg.mp hsub_int
          omega
        have hinv_P : (x 0 - algebraMap E K α)⁻¹ ∈ P.integers :=
          P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv, hord_sub]; norm_num)
        have hev_inv : h.gsEval (by omega) hcard hα ⟨(x 0 - algebraMap E K α)⁻¹, hinv_P⟩ =
            (α_pt 0 - α)⁻¹ := by
          have hmul1 : (⟨x 0 - algebraMap E K α, hsub_int⟩ : P.integers) *
              ⟨(x 0 - algebraMap E K α)⁻¹, hinv_P⟩ = 1 := by
            apply Subtype.ext; change (x 0 - algebraMap E K α) * (x 0 - algebraMap E K α)⁻¹ = 1
            exact mul_inv_cancel₀ hne_sub
          have hmap := congrArg (h.gsEval (by omega) hcard hα) hmul1
          rw [map_mul, map_one, hev_sub] at hmap
          exact eq_inv_of_mul_eq_one_right hmap
        have hv'_sub : (⟨v' i, hv'_int_pts α_pt hα i⟩ : P.integers) =
            ⟨(x 0 - algebraMap E K α)⁻¹, hinv_P⟩ * ⟨_, hlin_int⟩ := by
          apply Subtype.ext; change v' i = _; simp [v', hi, halg_pi]
        rw [hv'_sub, map_mul, hev_inv, hlin_eval]
      · simp only [hi, ↓reduceIte, one_mul]
        have hv'_sub : (⟨v' i, hv'_int_pts α_pt hα i⟩ : P.integers) = ⟨_, hlin_int⟩ := by
          apply Subtype.ext; change v' i = _; simp [v', hi]
        rw [hv'_sub, hlin_eval]
    -- Verify `serMatUpdate`!
    have hser'_dims : MatDims D N (serMatUpdate D N r (gsInvLinSer N D s0 α) M st.2.2) :=
      matDims_serMatUpdate D N r (gsInvLinSer N D s0 α) M st.2.2
    have hser'_eq : ∀ (i : Fin D) (k : ℕ), k < N →
        ((serMatUpdate D N r (gsInvLinSer N D s0 α) M st.2.2).getD i.val []).getD k 0 =
          Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ L_pole * v' i) := by
      intro i k hk
      have ht_ne : t_unif ≠ 0 := inv_ne_zero (h.coord_ne_zero (by omega) (Fin.last m))
      have hlin_ser_int : t_unif ^ L_pole *
          (∑ l : Fin D, algebraMap E K (MM i l) * inv.v l) ∈ Pinf.integers := by
        rw [Finset.mul_sum]
        refine sum_mem fun l _ => ?_
        have hord_l : 0 ≤ Pinf.ord (t_unif ^ L_pole * inv.v l) := by
          by_cases hvl : inv.v l = 0
          · simp [hvl]
          · rw [Pinf.ord_mul (pow_ne_zero L_pole ht_ne) hvl, Pinf.ord_pow, ht]
            linarith [inv.hpole l]
        rw [show t_unif ^ L_pole * (algebraMap E K (MM i l) * inv.v l) =
          algebraMap E K (MM i l) * (t_unif ^ L_pole * inv.v l) by ring]
        exact mul_mem (Pinf.algebraMap_mem_integers _) (Pinf.mem_integers_iff_ord_nonneg.mpr hord_l)
      let rowL := polySum N ((List.range D).map fun l =>
        polyScale N (matGet M i.val l) (st.2.2.getD l []))
      have hrow_ag : ∀ j < N, rowL.getD j 0 =
          Pinf.laurentCoeff hdeg ht (j : ℤ)
            (t_unif ^ L_pole * ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l) := by
        intro j hj
        rw [getD_polySum, ite_eq_left hj, List.map_map, list_sum_range_eq_fin,
          Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [Function.comp_apply]
        rw [getD_polyScale, ite_eq_left hj, inv.hser_eq l j hj]
        rw [show t_unif ^ L_pole * (algebraMap E K (MM i l) * inv.v l) =
          MM i l • (t_unif ^ L_pole * inv.v l) by rw [Algebra.smul_def]; ring,
          map_smul, smul_eq_mul]
        rfl
      have hget_ser : (serMatUpdate D N r (gsInvLinSer N D s0 α) M st.2.2).getD i.val [] =
          if i.val < r then polyMulTrunc N (gsInvLinSer N D s0 α) rowL else rowL :=
        getD_serMatUpdate D N r (gsInvLinSer N D s0 α) M st.2.2 i.isLt
      rw [hget_ser]
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceIte]
        have hv'_mul : t_unif ^ L_pole * v' i =
            (x 0 - algebraMap E K α)⁻¹ *
              (t_unif ^ L_pole * ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l) := by
          dsimp only [v']; rw [ite_eq_left hi, halg_pi]; ring
        rw [hv'_mul, getD_polyMulTrunc, ite_eq_left hk]
        -- Power-series product agreement modulo `t ^ N`!
        have hcoe : ∀ (z : K) (hz : z ∈ Pinf.integers) (j : ℕ),
            Pinf.laurentCoeff hdeg ht (j : ℤ) z =
              PowerSeries.coeff j (Pinf.powerSeriesExpansion hdeg ht ⟨z, hz⟩) := fun z hz j => by
          rw [Place.laurentCoeff_apply]
          exact (congrArg (fun s => HahnSeries.coeff s (j : ℤ))
            (Pinf.laurentSeriesExpansion_coe hdeg ht ⟨z, hz⟩)).trans
              (HahnSeries.ofPowerSeries_apply_coeff _ j)
        have hprod_int : (x 0 - algebraMap E K α)⁻¹ *
            (t_unif ^ L_pole * ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l) ∈ Pinf.integers :=
          mul_mem hinv_int hlin_ser_int
        rw [hcoe _ hprod_int k,
          show (⟨_, hprod_int⟩ : Pinf.integers) = ⟨_, hinv_int⟩ * ⟨_, hlin_ser_int⟩ from rfl,
          map_mul, PowerSeries.coeff_mul, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => (listToPoly (gsInvLinSer N D s0 α)).coeff a * (listToPoly rowL).coeff b) k,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => PowerSeries.coeff a (Pinf.powerSeriesExpansion hdeg ht ⟨_, hinv_int⟩) *
              PowerSeries.coeff b (Pinf.powerSeriesExpansion hdeg ht ⟨_, hlin_ser_int⟩)) k]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [coeff_listToPoly, coeff_listToPoly, hinv_ag j (by omega), hrow_ag (k - j) (by omega),
          hcoe _ hinv_int j, hcoe _ hlin_ser_int (k - j)]
      · simp only [hi, ↓reduceIte]
        have hv'_eq : t_unif ^ L_pole * v' i =
            t_unif ^ L_pole * ∑ l : Fin D, algebraMap E K (MM i l) * inv.v l := by
          dsimp only [v']; rw [ite_eq_right hi, one_mul]
        rw [hv'_eq]
        exact hrow_ag k hk
    -- Verify preservation of local maximality for all `β ∈ processed` (`β ≠ α`)!
    have hA_le : inv.hbas.orderSubalgebra ≤ hbas'.orderSubalgebra := by
      intro z hz
      obtain ⟨pz, hpz⟩ := inv.hbas.mem_orderSubalgebra_iff_exists_poly.mp hz
      rw [hbas'.mem_orderSubalgebra_iff_exists_poly]
      refine ⟨fun i => (if i.val < r then π else 1) * ∑ l : Fin D, pz l * C (MMinv l i), ?_⟩
      have hsum_v : ∑ i : Fin D, algebraMap E[X] K ((if i.val < r then π else 1) *
          ∑ l : Fin D, pz l * C (MMinv l i)) * v' i =
          ∑ l : Fin D, algebraMap E[X] K (pz l) * inv.v l := by
        have hpi0 : algebraMap E[X] K π ≠ 0 := by rw [halg_pi]; exact hne_sub
        have hterm : ∀ i : Fin D,
            algebraMap E[X] K ((if i.val < r then π else 1) *
              ∑ l : Fin D, pz l * C (MMinv l i)) * v' i =
            (∑ l : Fin D, algebraMap E[X] K (pz l) * algebraMap E K (MMinv l i)) *
              (∑ a : Fin D, algebraMap E K (MM i a) * inv.v a) := by
          intro i
          dsimp only [v']
          rw [map_mul, map_sum]
          have hcan : algebraMap E[X] K (if i.val < r then π else 1) *
              (if i.val < r then (algebraMap E[X] K π)⁻¹ else 1) = 1 := by
            split_ifs
            · exact mul_inv_cancel₀ hpi0
            · simp
          have hsumC : ∑ l : Fin D, algebraMap E[X] K (pz l * C (MMinv l i)) =
              ∑ l : Fin D, algebraMap E[X] K (pz l) * algebraMap E K (MMinv l i) :=
            Finset.sum_congr rfl fun l _ => by
              rw [map_mul, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] K]
          rw [hsumC]
          calc algebraMap E[X] K (if i.val < r then π else 1) *
                (∑ l : Fin D, algebraMap E[X] K (pz l) * algebraMap E K (MMinv l i)) *
                ((if i.val < r then (algebraMap E[X] K π)⁻¹ else 1) *
                  ∑ a : Fin D, algebraMap E K (MM i a) * inv.v a)
              = (algebraMap E[X] K (if i.val < r then π else 1) *
                  (if i.val < r then (algebraMap E[X] K π)⁻¹ else 1)) *
                ((∑ l : Fin D, algebraMap E[X] K (pz l) * algebraMap E K (MMinv l i)) *
                  ∑ a : Fin D, algebraMap E K (MM i a) * inv.v a) := by ring
            _ = _ := by rw [hcan, one_mul]
        simp_rw [hterm]
        calc ∑ i : Fin D, (∑ l : Fin D, algebraMap E[X] K (pz l) * algebraMap E K (MMinv l i)) *
              (∑ a : Fin D, algebraMap E K (MM i a) * inv.v a)
            = ∑ l : Fin D, ∑ a : Fin D, algebraMap E[X] K (pz l) *
                algebraMap E K ((MMinv * MM) l a) * inv.v a := by
              have h1 : ∀ i : Fin D,
                  (∑ l : Fin D, algebraMap E[X] K (pz l) * algebraMap E K (MMinv l i)) *
                    (∑ a : Fin D, algebraMap E K (MM i a) * inv.v a) =
                  ∑ l : Fin D, ∑ a : Fin D,
                    algebraMap E[X] K (pz l) * (algebraMap E K (MMinv l i) *
                      algebraMap E K (MM i a)) * inv.v a := fun i => by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => by ring
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [map_mul]
          _ = ∑ l : Fin D, algebraMap E[X] K (pz l) * inv.v l := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hMM', Finset.sum_eq_single l]
              · simp
              · intro a _ hne; simp [hne.symm]
              · intro hnot; exact absurd (Finset.mem_univ l) hnot
      exact hpz.trans hsum_v.symm
    have hstep_pi : ∀ z ∈ hbas'.orderSubalgebra,
        algebraMap E[X] K π * z ∈ inv.hbas.orderSubalgebra := by
      intro z hz
      obtain ⟨pz, hpz⟩ := hbas'.mem_orderSubalgebra_iff_exists_poly.mp hz
      rw [hpz, Finset.mul_sum]
      refine sum_mem fun i _ => ?_
      have hpi_vi : algebraMap E[X] K π * v' i ∈ inv.hbas.orderSubalgebra := by
        dsimp only [v']
        have hpi0 : algebraMap E[X] K π ≠ 0 := by rw [halg_pi]; exact hne_sub
        split_ifs with hi
        · rw [← mul_assoc, mul_inv_cancel₀ hpi0, one_mul]
          exact liftCoords_mem_orderSubalgebra inv.hbas (MM i)
        · rw [one_mul]
          exact mul_mem (algebraMap_mem _ π) (liftCoords_mem_orderSubalgebra inv.hbas (MM i))
      rw [mul_left_comm]
      exact mul_mem (algebraMap_mem _ (pz i)) hpi_vi
    have hloc_max' : ∀ β ∈ processed, ∀ y ∈ integralClosure E[X] K, ∀ e : ℕ,
        algebraMap E[X] K ((X - C β) ^ e) * y ∈ hbas'.orderSubalgebra → y ∈ hbas'.orderSubalgebra :=
      fun β hβ => local_maximality_preserved hA_le (fun hEq => by subst hEq; exact hα_not_mem hβ)
        hstep_pi (inv.hloc_max β hβ)
    let inv_out : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
        hQ hcard h pts processed
        (tensorScaleAt D L r α (tensorChangeBasis D L M Minv st.1),
          (evalMatUpdate D r pts.length α pts0 M st.2.1,
            serMatUpdate D N r (gsInvLinSer N D s0 α) M st.2.2)) := {
      v := v'
      T := T'
      hbas := hbas'
      dMax := inv.dMax + 1
      hdegT := hT'_deg
      hpot := hpot'
      hdisc_dvd := hdisc_dvd_all
      hpole := hpole'
      hTL_shape := hT'_shape
      hTL_eq := hT'_eq
      heval_dims := heval'_dims
      hv_int_pts := hv'_int_pts
      heval_eq := heval'_eq
      hser_dims := hser'_dims
      hser_eq := hser'_eq
      hloc_max := hloc_max' }
    refine ⟨inv_out.castState hst'.symm, Or.inr ?_⟩
    change (discPoly T').natDegree + 2 ≤ (discPoly inv.T).natDegree
    omega

/-- **Single-Place Convergence:** iterating `gsRoundTwoStep` `Rmax` times at `α` when
`(discPoly inv.T).natDegree ≤ 2 * Rmax` adds `α` to the locally-maximal set `processed`. -/
private theorem gsRoundTwoAtPlace_spec {E K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field K] [Algebra E K] {Q m L N L_pole B_pot Rmax : ℕ}
    (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2) (hL : B_pot + 1 < L)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    {pts : List (List E)} {pts0 : List E}
    (hpts0 : ∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E),
      pts.getD idx [] = List.ofFn α_pt → pts0.getD idx 0 = α_pt 0)
    {s0 : List E} {α : E} (hαV : α ^ Q + α = 0)
    {processed : List E} (hα_not_mem : α ∉ processed)
    {st : RoundTwoState E} (inv : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts processed st)
    (hRmax : (discPoly inv.T).natDegree ≤ 2 * Rmax)
    (hs0 : ∀ k < N, s0.getD k 0 =
      (h.inftyPlace (by omega) hcard).laurentCoeff (h.degree_inftyPlace (by omega) hcard)
        (ord_inv_last_eq_one hQ hcard h) (k : ℤ) ((x (Fin.last m))⁻¹ ^ (Q ^ m) * x 0))
    (hs0_const : (h.inftyPlace (by omega) hcard).laurentCoeff (h.degree_inftyPlace (by omega) hcard)
      (ord_inv_last_eq_one hQ hcard h) 0 ((x (Fin.last m))⁻¹ ^ (Q ^ m) * x 0) = 1) :
    let st' := gsRoundTwoAtPlace (Q ^ m) L N (Fintype.card E) pts.length Rmax pts0 α
      (gsInvLinSer N (Q ^ m) s0 α) st
    ∃ inv' : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts (α :: processed) st',
      (discPoly inv'.T).natDegree ≤ (discPoly inv.T).natDegree := by
  let D := Q ^ m
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  have ⟨_, _, _⟩ := gsIsScalarTower_poly_ratFunc h
  have ⟨_, _, _⟩ := gsTower_finiteDimensional_and_separable (by omega) hcard h
  let stepFn := gsRoundTwoStep D L N (Fintype.card E) pts.length pts0 α (gsInvLinSer N D s0 α)
  have hiter : ∀ t : ℕ,
      ∃ inv_t : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
        hQ hcard h pts processed (stepFn^[t] st),
        (discPoly inv_t.T).natDegree ≤ (discPoly inv.T).natDegree ∧
        (((multiplierBasis D (Fintype.card E) α (stepFn^[t] st).1).isEmpty = true) ∨
          (discPoly inv_t.T).natDegree + 2 * t ≤ (discPoly inv.T).natDegree) := by
    intro t
    induction t with
    | zero => exact ⟨inv, le_rfl, Or.inr (by simp)⟩
    | succ t ih =>
      obtain ⟨inv_t, hle_t, hdisj⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases hdisj with hEmpty_t | hdeg_t
      · have hfix : stepFn (stepFn^[t] st) = stepFn^[t] st :=
          gsRoundTwoStep_of_isEmpty hEmpty_t
        exact ⟨inv_t.castState hfix.symm, hle_t, Or.inl (by rw [hfix]; exact hEmpty_t)⟩
      · obtain ⟨inv_next, hstep⟩ :=
          gsRoundTwoStep_spec hQ hcard hL h hpts0 hαV hα_not_mem inv_t hs0 hs0_const
        rcases hstep with ⟨hEmpty, hfix, hTeq, _⟩ | hdrop
        · refine ⟨inv_next, by rw [hTeq]; exact hle_t, Or.inl ?_⟩
          change (multiplierBasis D (Fintype.card E) α
            (gsRoundTwoStep (Q ^ m) L N (Fintype.card E) pts.length pts0 α
              (gsInvLinSer N (Q ^ m) s0 α) (stepFn^[t] st)).1).isEmpty = true
          rw [hfix]; exact hEmpty
        · exact ⟨inv_next, by omega, Or.inr (by omega)⟩
  obtain ⟨inv_R, hle_R, hdisj_R⟩ := hiter Rmax
  -- Check one extra step from `inv_R`: if `U` were nonempty, `discPoly` would drop by `≥ 2`,
  -- contradicting `deg ≤ 0` when `hdisj_R = Or.inr`!
  obtain ⟨inv_chk, hchk⟩ :=
    gsRoundTwoStep_spec hQ hcard hL h hpts0 hαV hα_not_mem inv_R hs0 hs0_const
  have hmult_R : multiplierOrder inv_R.hbas α = inv_R.hbas.orderSubalgebra := by
    rcases hchk with ⟨_, _, _, hmult⟩ | hdrop
    · exact hmult
    · rcases hdisj_R with hEmpty_R | hdeg_R
      · obtain ⟨N_sub, hN_iff, _, _, _, hU_span⟩ :=
          multiplierBasis_spec inv_R.hbas α inv_R.hTL_eq
        have hU_nil : multiplierBasis D (Fintype.card E) α (stepFn^[Rmax] st).1 = [] :=
          List.isEmpty_iff.mp hEmpty_R
        have hbot : multiplierSubspace inv_R.T α N_sub = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro u hu
          obtain ⟨c, hc⟩ := hU_span u hu
          ext j; rw [hc j, Pi.zero_apply]
          refine Finset.sum_eq_zero fun idx _ => ?_
          have hlen0 : (multiplierBasis (Q ^ m) (Fintype.card E) α
              (stepFn^[Rmax] st).1).length = 0 := by
            dsimp only [D] at hU_nil; rw [hU_nil]; rfl
          have hlt : idx.val < 0 := by rw [← hlen0]; exact idx.isLt
          exact absurd hlt (Nat.not_lt_zero _)
        exact multiplierOrder_eq_of_multiplierSubspace_eq_bot inv_R.hbas α N_sub hN_iff hbot
      · omega
  have hloc_α : ∀ y ∈ integralClosure E[X] K, ∀ e : ℕ,
      algebraMap E[X] K ((X - C α) ^ e) * y ∈ inv_R.hbas.orderSubalgebra →
        y ∈ inv_R.hbas.orderSubalgebra :=
    local_maximality_of_multiplierOrder_eq inv_R.hbas α hmult_R
  exact ⟨{
    v := inv_R.v
    T := inv_R.T
    hbas := inv_R.hbas
    dMax := inv_R.dMax
    hdegT := inv_R.hdegT
    hpot := inv_R.hpot
    hdisc_dvd := inv_R.hdisc_dvd
    hpole := inv_R.hpole
    hTL_shape := inv_R.hTL_shape
    hTL_eq := inv_R.hTL_eq
    heval_dims := inv_R.heval_dims
    hv_int_pts := inv_R.hv_int_pts
    heval_eq := inv_R.heval_eq
    hser_dims := inv_R.hser_dims
    hser_eq := inv_R.hser_eq
    hloc_max := fun β hβ => by
      rcases List.mem_cons.mp hβ with rfl | hβ'
      · exact hloc_α
      · exact inv_R.hloc_max β hβ' }, hle_R⟩

private theorem tensorShape_gsBuildInitTensor {E : Type*} [Ring E] {Q L : ℕ} (hQ : 4 ≤ Q) :
    ∀ k : ℕ, TensorShape (Q ^ k) L (gsBuildInitState E L Q k).1
  | 0 => by
    refine ⟨rfl, fun m1 hm1 => ?_⟩
    rw [gsBuildInitState_zero_fst] at hm1
    simp only [List.mem_singleton] at hm1; subst hm1
    refine ⟨rfl, fun m2 hm2 => ?_⟩
    simp only [List.mem_singleton] at hm2; subst hm2
    refine ⟨rfl, fun p hp => ?_⟩
    simp only [List.mem_singleton] at hp; subst hp
    exact length_psOne L
  | k + 1 => by
    have ih := tensorShape_gsBuildInitTensor (E := E) (L := L) hQ k
    have hD_pos : 0 < Q ^ k := pow_pos (by omega) k
    have hD_eq : (gsBuildInitState E L Q k).1.length = Q ^ k := ih.1
    have hget_len : ∀ a b c : ℕ, a < Q ^ k → b < Q ^ k → c < Q ^ k →
        ((((gsBuildInitState E L Q k).1.getD a []).getD b []).getD c []).length = L := by
      intro a b c ha hb hc
      have ha' : a < (gsBuildInitState E L Q k).1.length := by omega
      have hm1 := ih.2 _ (List.getElem_mem ha')
      have hb' : b < ((gsBuildInitState E L Q k).1[a]'ha').length := by rw [hm1.1]; exact hb
      have hm2 := hm1.2 _ (List.getElem_mem hb')
      have hc' : c < (((gsBuildInitState E L Q k).1[a]'ha')[b]'hb').length := by
        rw [hm2.1]; exact hc
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
        List.getElem?_eq_getElem hb', List.getElem?_eq_getElem hc'] using
        hm2.2 _ (List.getElem_mem hc')
    rw [gsBuildInitState_succ, gsInitOrderStep_fst]
    refine ⟨by simp [pow_succ'], fun m1 hm1 => ?_⟩
    simp only [List.mem_map, List.mem_range] at hm1
    obtain ⟨i, _, rfl⟩ := hm1
    refine ⟨by simp [pow_succ'], fun m2 hm2 => ?_⟩
    simp only [List.mem_map, List.mem_range] at hm2
    obtain ⟨j, _, rfl⟩ := hm2
    refine ⟨by simp [pow_succ'], fun p hp => ?_⟩
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨k', _, rfl⟩ := hp
    split_ifs
    · rw [hD_eq]
      exact hget_len _ _ _ (Nat.mod_lt _ hD_pos) (Nat.mod_lt _ hD_pos) (Nat.mod_lt _ hD_pos)
    · exact List.length_replicate
    · exact length_polyMulTrunc L _ _
    · exact length_polyMulTrunc L _ _
    · exact List.length_replicate

private theorem gsRoundTwoLoop_fold {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K]
    [Algebra E K] {Q m L N L_pole B_pot Rmax : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    (hB_pot_lt : B_pot + 1 < L) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    {pts : List (List E)} {pts0 : List E}
    (hpts0 : ∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E),
      pts.getD idx [] = List.ofFn α_pt → pts0.getD idx 0 = α_pt 0)
    {s0 : List E}
    (hs0_ag : ∀ k < N, s0.getD k 0 =
      (h.inftyPlace (by omega) hcard).laurentCoeff (h.degree_inftyPlace (by omega) hcard)
        (ord_inv_last_eq_one hQ hcard h) (k : ℤ) ((x (Fin.last m))⁻¹ ^ (Q ^ m) * x 0))
    (hs0_const : (h.inftyPlace (by omega) hcard).laurentCoeff (h.degree_inftyPlace (by omega) hcard)
      (ord_inv_last_eq_one hQ hcard h) 0 ((x (Fin.last m))⁻¹ ^ (Q ^ m) * x 0) = 1) :
    ∀ (rem processed : List E) (st : RoundTwoState E)
      (inv : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
        hQ hcard h pts processed st),
      rem.Nodup → (∀ α ∈ rem, α ∉ processed) → (∀ α ∈ rem, α ^ Q + α = 0) →
      (discPoly inv.T).natDegree ≤ 2 * Rmax →
      ∃ inv' : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
        hQ hcard h pts (rem.reverse ++ processed)
        (gsRoundTwoLoop (Q ^ m) L N (Fintype.card E) pts.length Rmax pts0 s0 rem st),
        (discPoly inv'.T).natDegree ≤ 2 * Rmax
  | [], processed, st, inv, _, _, _, hdisc_le => ⟨inv, hdisc_le⟩
  | α :: rest, processed, st, inv, hnd, hdisj, hV, hdisc_le => by
    rw [List.nodup_cons] at hnd
    obtain ⟨inv1, hdeg1⟩ := gsRoundTwoAtPlace_spec hQ hcard hB_pot_lt h hpts0
      (hV α List.mem_cons_self) (hdisj α List.mem_cons_self) inv hdisc_le hs0_ag hs0_const
    obtain ⟨inv2, hdeg2⟩ := gsRoundTwoLoop_fold hQ hcard hB_pot_lt h hpts0 hs0_ag hs0_const
      rest (α :: processed) _ inv1 hnd.2
      (fun β hβ hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hnd.1 hβ
        · exact hdisj β (List.mem_cons_of_mem _ hβ) hmem')
      (fun β hβ => hV β (List.mem_cons_of_mem _ hβ)) (hdeg1.trans hdisc_le)
    have hlist : (α :: rest).reverse ++ processed = rest.reverse ++ (α :: processed) := by
      simp [List.reverse_cons, List.append_assoc]
    exact ⟨inv2.castProcessed hlist.symm, hdeg2⟩

/-- **Global Maximality of Constructive Round-2:** starting from the initial order of a level-`m`
second Garcia–Stichtenoth tower (`4 ≤ Q`, `|E| = Q ^ 2`), `gsRoundTwoLoop` outputs a maximal
`E[X]`-order basis `v_max : Fin D → K` (`h_max.orderSubalgebra = integralClosure E[X] K`) with
`-ord_{P_∞}(v_max i) ≤ 2 * D ^ 3`, exact splitting-point evaluations on `pts`, and exact uniformly
shifted Laurent series at `P_∞` modulo `t ^ N`. -/
theorem gsRoundTwoLoop_spec {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K]
    [Algebra E K] {Q m L N L_pole : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    (hL : Q ^ 4 * (Q ^ m) ^ 2 + Q ^ 2 * (Q ^ m) ^ 3 + 2 < L)
    (hL_pole : 2 * (Q ^ m) ^ 3 ≤ L_pole)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    {pts : List (List E)} {pts0 : List E}
    (hpts0 : ∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E),
      pts.getD idx [] = List.ofFn α_pt → pts0.getD idx 0 = α_pt 0)
    {coordSeries : List (List E)} {shifts : List ℕ}
    (hshifts : ∀ i : Fin (m + 1), shifts.getD i.val 0 = Q ^ (m - i.val)) :
    let Pinf := h.inftyPlace (by omega) hcard
    let hdeg : Pinf.degree = 1 := h.degree_inftyPlace (by omega) hcard
    let t_unif : K := (x (Fin.last m))⁻¹
    let ht : Pinf.ord t_unif = 1 := by
      rw [Pinf.ord_inv]
      have h1 : Pinf.ord (x (Fin.last m)) = -1 := by
        simpa [Pinf, Fin.val_last] using h.ord_inftyPlace (by omega) hcard (Fin.last m)
      rw [h1]; norm_num
    let D := Q ^ m
    (∀ (i : Fin (m + 1)) (k : ℕ), k < N →
      (coordSeries.getD i.val []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ (Q ^ (m - i.val)) * x i)) →
    Pinf.laurentCoeff hdeg ht 0 (t_unif ^ D * x 0) = 1 →
    let st0 : RoundTwoState E :=
      (gsBuildInitTensor E L Q m,
        (gsBuildInitEval L Q m pts, gsBuildInitSer N Q m D L_pole coordSeries shifts))
    let stMax := gsRoundTwoLoop D L N (Fintype.card E) pts.length (Q ^ 2 * D ^ 3)
      pts0 (coordSeries.getD 0 []) (gsZeroLocusList E Q) st0
    let _ := gsRatFuncAlgebra h
    let _ := gsPolyAlgebra h
    ∃ (v : Fin D → K) (T : Fin D → Fin D → Fin D → E[X]) (hbas : IsOrderBasis (E := E) v T)
      (hv_int : ∀ (α_pt : Fin (m + 1) → E) (hα : α_pt ∈ gsPoints E Q m) (i : Fin D),
        v i ∈ (h.gsPlace (by omega) hcard hα).integers),
      hbas.orderSubalgebra = integralClosure E[X] K ∧
      (∀ i j k : Fin D, (T i j k).natDegree ≤ Q ^ 4 * D ^ 2 + Q ^ 2 * D ^ 3) ∧
      (∀ i : Fin D, -(L_pole : ℤ) ≤ Pinf.ord (v i)) ∧
      MatDims D pts.length stMax.2.1 ∧
      (∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E)
        (hα : α_pt ∈ gsPoints E Q m), pts.getD idx [] = List.ofFn α_pt →
        ∀ i : Fin D, matGet stMax.2.1 i.val idx =
          h.gsEval (by omega) hcard hα ⟨v i, hv_int α_pt hα i⟩) ∧
      MatDims D N stMax.2.2 ∧
      ∀ (i : Fin D) (k : ℕ), k < N →
        (stMax.2.2.getD i.val []).getD k 0 =
          Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ L_pole * v i) := by
  intro Pinf hdeg t_unif ht D hcs hs0_const st0 stMax
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  have ⟨_, _, _⟩ := gsIsScalarTower_poly_ratFunc h
  have ⟨_, _, _⟩ := gsTower_finiteDimensional_and_separable (by omega) hcard h
  have hQ2m4 : Q ^ (2 * m + 4) < L := by
    have hpow : Q ^ (2 * m + 4) = Q ^ 4 * (Q ^ m) ^ 2 := by
      rw [pow_add, mul_comm 2 m, pow_mul, mul_comm (Q ^ 4)]
    omega
  have hQ2m2 : Q ^ (2 * m + 2) < L := by
    have : Q ^ (2 * m + 2) ≤ Q ^ (2 * m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨T0, _, _, hbas0, hdisc0_dvd, hdegT0, _, _, _, _, hTL0_spec, _, _⟩ :=
    gsBuildInitTensor_spec hQ hcard h hQ2m4
  obtain ⟨heval0_len, heval0_rows, heval0_eq⟩ :=
    gsBuildInitEval_spec (by omega) hcard hQ2m2 h pts
  obtain ⟨hser0_len, hser0_rows, hser0_eq⟩ :=
    gsBuildInitSer_spec hQ hcard hL_pole h hshifts hcs
  have hdegT0' : ∀ i j k : Fin D, (T0 i j k).natDegree ≤ Q ^ 2 * D ^ 2 := fun i j k => by
    have hpow : Q ^ (2 * m + 2) = Q ^ 2 * D ^ 2 := by
      dsimp only [D]
      rw [pow_add, mul_comm 2 m, pow_mul, mul_comm (Q ^ 2)]
    rw [← hpow]
    exact hdegT0 i j k
  have hdisc0_deg : (discPoly T0).natDegree ≤ 2 * (Q ^ 2 * D ^ 3) := by
    have h1 := natDegree_discPoly_le hdegT0'
    calc (discPoly T0).natDegree ≤ 2 * D * (Q ^ 2 * D ^ 2) := h1
      _ = 2 * (Q ^ 2 * D ^ 3) := by ring
  have hTL0_shape : TensorShape D L (gsBuildInitTensor E L Q m) :=
    tensorShape_gsBuildInitTensor hQ m
  let B_pot : ℕ := Q ^ 4 * (Q ^ m) ^ 2 + Q ^ 2 * (Q ^ m) ^ 3
  have hB_pot_lt : B_pot + 1 < L := by dsimp only [B_pot]; omega
  have hpot0 : Q ^ 2 * (Q ^ m) ^ 2 + (discPoly T0).natDegree / 2 ≤ B_pot := by
    have hQ2_le : Q ^ 2 * (Q ^ m) ^ 2 ≤ Q ^ 4 * (Q ^ m) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    dsimp only [B_pot, D] at hdisc0_deg ⊢
    omega
  let inv0 : RoundTwoInv (L := L) (N := N) (L_pole := L_pole) (B_pot := B_pot)
      hQ hcard h pts [] st0 := {
    v := gsInitBasis h
    T := T0
    hbas := hbas0
    dMax := Q ^ 2 * (Q ^ m) ^ 2
    hdegT := hdegT0'
    hpot := hpot0
    hdisc_dvd := hdisc0_dvd
    hpole := fun i => le_trans (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hL_pole))
      (gsInitBasis_ord_inftyPlace_ge hQ hcard h i)
    hTL_shape := hTL0_shape
    hTL_eq := hTL0_spec.2
    heval_dims := ⟨heval0_len, heval0_rows⟩
    hv_int_pts := fun α_pt hα i => gsInitBasis_mem_integers_gsPlace (by omega) hcard h i hα
    heval_eq := fun idx hidx α_pt hα hpts_idx i => heval0_eq idx hidx α_pt hα hpts_idx i
    hser_dims := ⟨hser0_len, hser0_rows⟩
    hser_eq := hser0_eq
    hloc_max := fun _ hmem => absurd hmem (List.not_mem_nil) }
  have hs0_ag : ∀ k < N, (coordSeries.getD 0 []).getD k 0 =
      Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ (Q ^ m) * x 0) := fun k hk => by
    simpa using hcs 0 k hk
  have hvs_nd : (gsZeroLocusList E Q).Nodup := nodup_gsZeroLocusList E Q
  have hvs_V : ∀ α ∈ gsZeroLocusList E Q, α ^ Q + α = 0 := fun α hα =>
    mem_gsZeroLocusList_iff.mp hα
  obtain ⟨invF, _⟩ := gsRoundTwoLoop_fold hQ hcard hB_pot_lt h hpts0 hs0_ag hs0_const
    (gsZeroLocusList E Q) [] st0 inv0 hvs_nd (fun _ _ => List.not_mem_nil) hvs_V hdisc0_deg
  -- Finally prove `invF.hbas.orderSubalgebra = integralClosure E[X] K`!
  have hmax : invF.hbas.orderSubalgebra = integralClosure E[X] K := by
    classical
    let V : Finset E := Finset.univ.filter fun a : E => a ^ Q + a = 0
    have hV_poly : (X ^ Q + X : E[X]) = ∏ α ∈ V, (X - C α) := by
      rw [← additivePolynomial_gsSubgroup (E := E) (Q := Q) (by omega) hcard,
        (gsSubgroup E Q (by omega) hcard).additivePolynomial_eq_prod]
      exact (Finset.prod_subtype V (fun a => by simp [V, mem_gsSubgroup_iff])
        (fun α => (X - C α : E[X]))).symm
    obtain ⟨M, hM⟩ := invF.hdisc_dvd
    have hdvd_prod : discPoly invF.T ∣ ∏ α ∈ V, (X - C α) ^ M := by
      rw [Finset.prod_pow, ← hV_poly]; exact hM
    refine le_antisymm invF.hbas.orderSubalgebra_le_integralClosure fun z hz => ?_
    obtain ⟨q, hq⟩ := hdvd_prod
    have hprod_mem : algebraMap E[X] K (∏ α ∈ V, (X -
      C α) ^ M) * z ∈ invF.hbas.orderSubalgebra := by
      rw [hq, map_mul, mul_comm (algebraMap E[X] K (discPoly invF.T)), mul_assoc]
      exact mul_mem (algebraMap_mem _ q) (invF.hbas.discPoly_mul_mem_span hz)
    have hloc_V : ∀ α ∈ V, ∀ y ∈ integralClosure E[X] K, ∀ e : ℕ,
        algebraMap E[X] K ((X - C α) ^ e) * y ∈ invF.hbas.orderSubalgebra →
          y ∈ invF.hbas.orderSubalgebra := by
      intro α hα
      have hα_mem : α ∈ (gsZeroLocusList E Q).reverse ++ [] := by
        rw [List.append_nil, List.mem_reverse, mem_gsZeroLocusList_iff]
        exact (Finset.mem_filter.mp hα).2
      exact invF.hloc_max α hα_mem
    have hstrip : ∀ (S : Finset E), (∀ α ∈ S, ∀ y ∈ integralClosure E[X] K, ∀ e : ℕ,
        algebraMap E[X] K ((X - C α) ^ e) * y ∈ invF.hbas.orderSubalgebra →
          y ∈ invF.hbas.orderSubalgebra) →
        ∀ y ∈ integralClosure E[X] K,
          algebraMap E[X] K (∏ α ∈ S, (X - C α) ^ M) * y ∈ invF.hbas.orderSubalgebra →
            y ∈ invF.hbas.orderSubalgebra := by
      intro S
      induction S using Finset.induction with
      | empty => intro _ y _ hy; simpa using hy
      | insert α S hα ihS =>
        intro hlocS y hy hmem
        rw [Finset.prod_insert hα, map_mul, mul_assoc] at hmem
        have htail_int : algebraMap E[X] K (∏ β ∈ S, (X - C β) ^ M) * y ∈
            integralClosure E[X] K := mul_mem (algebraMap_mem _ _) hy
        have htail_A := hlocS α (Finset.mem_insert_self α S) _ htail_int M hmem
        exact ihS (fun β hβ => hlocS β (Finset.mem_insert_of_mem hβ)) y hy htail_A
    exact hstrip V hloc_V z hz hprod_mem
  have hdegF : ∀ i j k : Fin D, (invF.T i j k).natDegree ≤ Q ^ 4 * D ^ 2 + Q ^ 2 * D ^ 3 :=
    fun i j k => (invF.hdegT i j k).trans (by have := invF.hpot; dsimp only [B_pot, D] at *; omega)
  exact ⟨invF.v, invF.T, invF.hbas, invF.hv_int_pts, hmax, hdegF, invF.hpole, invF.heval_dims,
    invF.heval_eq, invF.hser_dims, invF.hser_eq⟩

end RoundTwoLoop

end PaperLib.Computability

