module

public import PaperLib.AlgebraicGeometry.TangentPositivity.SimplicialFrobCover

/-!
# Abstract Deligne–Illusie Gluing and Row-Cohomology Dimension Bound

This module constructs the Deligne–Illusie lower-triangular gluing quasi-isomorphism
`Tot(D₀) ⟶ Tot(D₁)` for a `SimplicialFrobCover` in characteristic `p > n`, and deduces the
twisted Hodge-to-Frobenius-twisted row-cohomology dimension inequality.

## Main definitions

- `AlgebraicGeometry.SimplicialFrobCover.gluingHom`: the Deligne–Illusie lower-triangular morphism
  `Ψ : Tot(D₀) ⟶ Tot(D₁)` assembled from `thetaLocal`.

## Main results

- `AlgebraicGeometry.SimplicialFrobCover.isQuasiIso_gluingHom`: when `n < p`, `gluingHom` is a
  quasi-isomorphism of total complexes.
- `AlgebraicGeometry.SimplicialFrobCover.sum_finrank_row_le`: when `n < p`,
  `∑_{q ≤ m} dim_k H^{m - q}(D₀^{•, q}) ≤ ∑_{q ≤ m} dim_k H^{m - q}(D₁^{•, q})`.
-/

public section

open scoped ExteriorAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

namespace SimplicialFrobCover

variable {p : ℕ} [hp : Fact p.Prime] {k W₂ : Type u} [Field k] [CharP k p]
  [CommRing W₂] [Algebra W₂ k] {hW : PrimeFieldModP2Lift p k W₂} {M n : ℕ}
  (D : SimplicialFrobCover p k W₂ hW M n)

/-! ### Section 4: The Deligne–Illusie Gluing Morphism and Quasi-Isomorphism -/

private def gluingTerm (hn : n < p) (m p' q : ℕ) (hpq : p' + q = m)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M p') (r : Fin (p' + 1)) :
    FrobMod p k (D.ring γ) (⋀[D.ring γ]^q Ω[D.ring γ⁄k]) :=
  if ht : p' - r.1 + q < n + 1 then
    thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
      (p' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p' - r.1) q
      (backIdx r.1 (p' - r.1) (by omega))
      (extPowerMap k (D.ring (γ.front r.1 (by omega)))
        (D.res (Simplex.Sub.front γ r.1 (by omega))) (p' - r.1 + q)
        (c (BoundedDoubleComplex.totIdx r.1 (p' - r.1 + q) (by omega))
          (γ.front r.1 (by omega))))
  else 0

private lemma gluingTerm_add (hn : n < p) (m p' q : ℕ) (hpq : p' + q = m)
    (c₁ c₂ : D.zeroDiffComplex.tot.obj m) (γ : Simplex M p') (r : Fin (p' + 1)) :
    gluingTerm D hn m p' q hpq (c₁ + c₂) γ r =
      gluingTerm D hn m p' q hpq c₁ γ r + gluingTerm D hn m p' q hpq c₂ γ r := by
  unfold gluingTerm
  split_ifs with ht
  · let idx : BoundedDoubleComplex.TotIdx m :=
      BoundedDoubleComplex.totIdx r.1 (p' - r.1 + q) (by omega)
    let α := γ.front r.1 (by omega)
    have hadd : (c₁ + c₂) idx α = c₁ idx α + c₂ idx α := rfl
    rw [hadd, map_add, map_add]
  · rw [add_zero]

private lemma gluingTerm_smul (hn : n < p) (m p' q : ℕ) (hpq : p' + q = m)
    (a : k) (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M p') (r : Fin (p' + 1)) :
    gluingTerm D hn m p' q hpq (a • c) γ r = a • gluingTerm D hn m p' q hpq c γ r := by
  unfold gluingTerm
  split_ifs with ht
  · have hsmul : (a • c) (BoundedDoubleComplex.totIdx r.1 (p' - r.1 + q) (by omega))
        (γ.front r.1 (by omega)) =
      a • c (BoundedDoubleComplex.totIdx r.1 (p' - r.1 + q) (by omega))
        (γ.front r.1 (by omega)) := rfl
    rw [hsmul, LinearMap.map_smul,
      show a • extPowerMap k (D.ring (γ.front r.1 (by omega)))
          (D.res (Simplex.Sub.front γ r.1 (by omega))) (p' - r.1 + q)
          (c (BoundedDoubleComplex.totIdx r.1 (p' - r.1 + q) (by omega))
            (γ.front r.1 (by omega))) =
        algebraMap k (D.ring γ) a • extPowerMap k (D.ring (γ.front r.1 (by omega)))
          (D.res (Simplex.Sub.front γ r.1 (by omega))) (p' - r.1 + q)
          (c (BoundedDoubleComplex.totIdx r.1 (p' - r.1 + q) (by omega))
            (γ.front r.1 (by omega))) from (algebraMap_smul (D.ring γ) a _).symm,
      LinearMap.map_smul]
    rfl
  · rw [smul_zero]

private lemma gluingTerm_zero_of_eq (hn : n < p) (m p' q : ℕ) (hpq : p' + q = m)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M p') (r : Fin (p' + 1))
    (hc : c (BoundedDoubleComplex.totIdx r.1 (p' - r.1 + q) (by omega))
      (γ.front r.1 (by omega)) = 0) :
    gluingTerm D hn m p' q hpq c γ r = 0 := by
  unfold gluingTerm
  split_ifs with ht
  · rw [hc, map_zero, map_zero]
  · rfl

private lemma frobExtPowerMap_thetaLocal_face (hn : n < p) {p'' : ℕ}
    (γ : Simplex M (p'' + 1)) (kidx : Fin (p'' + 2)) (r : ℕ) (hr : r ≤ p'')
    (s q t : ℕ) (hrs : r + s = p'') (ht : t < n + 1)
    (ω : ⋀[D.ring ((γ.face kidx).front r hr)]^t Ω[D.ring ((γ.face kidx).front r hr)⁄k]) :
    D.frobExtPowerMap (Simplex.Sub.face γ kidx) q
      (thetaLocal p hW (D.lift (γ.face kidx)) (D.ring (γ.face kidx))
        (D.frobLift (γ.face kidx)) (D.isFrobLift (γ.face kidx))
        t (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) s q (backIdx r s hrs)
        (extPowerMap k (D.ring ((γ.face kidx).front r hr))
          (D.res (Simplex.Sub.front (γ.face kidx) r hr)) t ω)) =
    thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
      t (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) s q
      ⟨kidx.succAbove ∘ (backIdx r s hrs).1,
        kidx.strictMono_succAbove.comp (backIdx r s hrs).2⟩
      (extPowerMap k (D.ring ((γ.face kidx).front r hr))
        (D.res ((Simplex.Sub.front (γ.face kidx) r hr).trans (Simplex.Sub.face γ kidx))) t ω) := by
  apply FrobMod.ext
  rw [frobExtPowerMap_val]
  let fEmb : Fin (p'' + 1) ↪o Fin (p'' + 2) :=
    ⟨⟨kidx.succAbove, kidx.succAbove_right_injective⟩,
      fun {a b} ↦ kidx.strictMono_succAbove.le_iff_le⟩
  have hcomm : ∀ (i : Fin (p'' + 1)) (x : D.lift (γ.face kidx)),
      D.resLift (Simplex.Sub.face γ kidx) (D.frobLift (γ.face kidx) i x) =
        D.frobLift γ (fEmb i) (D.resLift (Simplex.Sub.face γ kidx) x) :=
    fun i x ↦ D.frobLift_natural (Simplex.Sub.face γ kidx) i (kidx.succAbove i) rfl x
  rw [thetaLocal_natural p hW (D.lift (γ.face kidx)) (D.ring (γ.face kidx))
      (D.resLift (Simplex.Sub.face γ kidx)) (D.res (Simplex.Sub.face γ kidx))
      (D.res_compat (Simplex.Sub.face γ kidx))
      (D.frobLift (γ.face kidx)) (D.isFrobLift (γ.face kidx))
      (D.frobLift γ ∘ fEmb) (fun i ↦ D.isFrobLift γ (fEmb i)) hcomm,
    D.extPowerMap_res_comp,
    thetaLocal_reindex p hW (D.lift γ) (D.ring γ) fEmb (D.frobLift γ) (D.isFrobLift γ)]
  rfl

private lemma zeroDiffComplex_tot_d_succ (m r t : ℕ) (hrt : (r + 1) + t = m + 1)
    (c : D.zeroDiffComplex.tot.obj m) (α : Simplex M (r + 1)) :
    D.zeroDiffComplex.tot.d m c (BoundedDoubleComplex.totIdx (r + 1) t hrt) α =
      ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.1 •
        (if j = 0 then D.trans α else 1) •
        extPowerMap k (D.ring (α.face j)) (D.res (Simplex.Sub.face α j)) t
          (c (BoundedDoubleComplex.totIdx r t (by omega)) (α.face j)) := by
  cases t with
  | zero =>
    exact congrFun (BoundedDoubleComplex.tot_d_apply_succ_zero D.zeroDiffComplex m c r hrt) α
  | succ t' =>
    have h1 := congrFun
      (BoundedDoubleComplex.tot_d_apply_succ_succ D.zeroDiffComplex m c r t' hrt) α
    have hdv : D.zeroDiffComplex.dv (r + 1) t'
        (c (BoundedDoubleComplex.totIdx (r + 1) t' (by omega))) = 0 := rfl
    have h2 : (D.zeroDiffComplex.dh r (t' + 1)
          (c (BoundedDoubleComplex.totIdx r (t' + 1) (by omega))) +
        (-1 : ℤ) ^ (r + 1) • D.zeroDiffComplex.dv (r + 1) t'
          (c (BoundedDoubleComplex.totIdx (r + 1) t' (by omega)))) α =
        D.zeroDiffComplex.dh r (t' + 1)
          (c (BoundedDoubleComplex.totIdx r (t' + 1) (by omega))) α := by
      rw [hdv, smul_zero, add_zero]
    exact h1.trans h2

private lemma gluing_rhs_term (hn : n < p) (m p'' q : ℕ) (hpq : (p'' + 1) + q = m + 1)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M (p'' + 1)) (r : Fin (p'' + 1)) :
    gluingTerm D hn (m + 1) (p'' + 1) q hpq (D.zeroDiffComplex.tot.d m c) γ r.succ =
    if ht : p'' - r.1 + q < n + 1 then
      ∑ j : Fin (r.1 + 2), (-1 : ℤ) ^ j.1 •
        (if j = 0 then D.trans γ else 1) •
        thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
          (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p'' - r.1) q
          (backIdx (r.1 + 1) (p'' - r.1) (by omega))
          (extPowerMap k (D.ring ((γ.front (r.1 + 1) (by omega)).face j))
            (D.res ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) j).trans
              (Simplex.Sub.front γ (r.1 + 1) (by omega)))) (p'' - r.1 + q)
            (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
              ((γ.front (r.1 + 1) (by omega)).face j)))
    else 0 := by
  unfold gluingTerm
  have hstep : ∀ (s t : ℕ) (hs : s = p'' - r.1) (ht' : t = p'' - r.1 + q)
      (hrs : r.1 + 1 + s = p'' + 1) (hrt : r.1 + 1 + t = m + 1),
      (if ht : t < n + 1 then
        thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
          t (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) s q (backIdx (r.1 + 1) s hrs)
          (extPowerMap k (D.ring (γ.front (r.1 + 1) (by omega)))
            (D.res (Simplex.Sub.front γ (r.1 + 1) (by omega))) t
            (D.zeroDiffComplex.tot.d m c
              (BoundedDoubleComplex.totIdx (r.1 + 1) t hrt)
              (γ.front (r.1 + 1) (by omega))))
      else 0) =
      if ht : p'' - r.1 + q < n + 1 then
        ∑ j : Fin (r.1 + 2), (-1 : ℤ) ^ j.1 •
          (if j = 0 then D.trans γ else 1) •
          thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
            (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p'' - r.1) q
            (backIdx (r.1 + 1) (p'' - r.1) (by omega))
            (extPowerMap k (D.ring ((γ.front (r.1 + 1) (by omega)).face j))
              (D.res ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) j).trans
                (Simplex.Sub.front γ (r.1 + 1) (by omega)))) (p'' - r.1 + q)
              (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                ((γ.front (r.1 + 1) (by omega)).face j)))
      else 0 := by
    intro s t hs ht' hrs hrt
    subst hs; subst ht'
    split_ifs with ht
    · let α := γ.front (r.1 + 1) (by omega)
      have hα_d := zeroDiffComplex_tot_d_succ D m r.1 (p'' - r.1 + q) hrt c α
      refine (congrArg _ (congrArg _ hα_d)).trans ?_
      refine (congrArg _ (map_sum _ _ _)).trans ((map_sum _ _ _).trans ?_)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, map_zsmul, extPowerMap_smul, LinearMap.map_smul, D.extPowerMap_res_comp]
      congr 2
      split_ifs with hj
      · exact D.trans_res (Simplex.Sub.front γ (r.1 + 1) (by omega)) rfl rfl
      · exact map_one _
    · rfl
  exact hstep (p'' + 1 - r.succ.1) (p'' + 1 - r.succ.1 + q) (by simp) (by simp)
    (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)

private lemma gluing_rhs_split (hn : n < p) (m p'' q : ℕ) (hpq : (p'' + 1) + q = m + 1)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M (p'' + 1)) :
    (∑ r : Fin (p'' + 2),
      gluingTerm D hn (m + 1) (p'' + 1) q hpq (D.zeroDiffComplex.tot.d m c) γ r) =
    ∑ r : Fin (p'' + 1),
      if ht : p'' - r.1 + q < n + 1 then
        ∑ j : Fin (r.1 + 2), (-1 : ℤ) ^ j.1 •
          (if j = 0 then D.trans γ else 1) •
          thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
            (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p'' - r.1) q
            (backIdx (r.1 + 1) (p'' - r.1) (by omega))
            (extPowerMap k (D.ring ((γ.front (r.1 + 1) (by omega)).face j))
              (D.res ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) j).trans
                (Simplex.Sub.front γ (r.1 + 1) (by omega)))) (p'' - r.1 + q)
              (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                ((γ.front (r.1 + 1) (by omega)).face j)))
      else 0 := by
  refine (Fin.sum_univ_succ _).trans ?_
  have h0 : gluingTerm D hn (m + 1) (p'' + 1) q hpq
      (D.zeroDiffComplex.tot.d m c) γ 0 = 0 := by
    refine gluingTerm_zero_of_eq D hn (m + 1) (p'' + 1) q hpq _ γ 0 ?_
    have hd0 : ∀ (t : ℕ) (h0t : 0 + t = m + 1),
        D.zeroDiffComplex.tot.d m c (BoundedDoubleComplex.totIdx 0 t h0t)
          (γ.front 0 (by omega)) = 0 := by
      intro t h0t
      cases t with
      | zero => omega
      | succ t' =>
        exact congrFun (BoundedDoubleComplex.tot_d_apply_zero_succ D.zeroDiffComplex m c t' h0t) _
    exact hd0 (p'' + 1 - 0 + q) (by omega)
  refine (congrArg (· + _) h0).trans ((zero_add _).trans ?_)
  exact Finset.sum_congr rfl fun r _ ↦ gluing_rhs_term D hn m p'' q hpq c γ r

private lemma gluing_lhs_h (hn : n < p) (m p'' q : ℕ) (hpq : (p'' + 1) + q = m + 1)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M (p'' + 1)) :
    (∑ kidx : Fin (p'' + 2), (-1 : ℤ) ^ kidx.1 •
      (if kidx = 0 then D.trans γ else 1) •
      D.frobExtPowerMap (Simplex.Sub.face γ kidx) q
        (∑ r : Fin (p'' + 1), gluingTerm D hn m p'' q (by omega) c (γ.face kidx) r)) =
    ∑ r : Fin (p'' + 1),
      if ht : p'' - r.1 + q < n + 1 then
        ∑ kidx : Fin (p'' + 2), (-1 : ℤ) ^ kidx.1 •
          (if kidx = 0 then D.trans γ else 1) •
          thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
            (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p'' - r.1) q
            ⟨kidx.succAbove ∘ (backIdx r.1 (p'' - r.1) (by omega)).1,
              kidx.strictMono_succAbove.comp (backIdx r.1 (p'' - r.1) (by omega)).2⟩
            (extPowerMap k (D.ring ((γ.face kidx).front r.1 (by omega)))
              (D.res ((Simplex.Sub.front (γ.face kidx) r.1 (by omega)).trans
                (Simplex.Sub.face γ kidx))) (p'' - r.1 + q)
              (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                ((γ.face kidx).front r.1 (by omega))))
      else 0 := by
  have hswap : ∀ kidx : Fin (p'' + 2),
      (-1 : ℤ) ^ kidx.1 • (if kidx = 0 then D.trans γ else 1) •
        D.frobExtPowerMap (Simplex.Sub.face γ kidx) q
          (∑ r : Fin (p'' + 1), gluingTerm D hn m p'' q (by omega) c (γ.face kidx) r) =
      ∑ r : Fin (p'' + 1),
        (-1 : ℤ) ^ kidx.1 • (if kidx = 0 then D.trans γ else 1) •
          D.frobExtPowerMap (Simplex.Sub.face γ kidx) q
            (gluingTerm D hn m p'' q (by omega) c (γ.face kidx) r) := fun kidx ↦ by
    rw [map_sum, Finset.smul_sum, Finset.smul_sum]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases ht : p'' - r.1 + q < n + 1
  · simp only [ht, ↓reduceDIte]
    refine Finset.sum_congr rfl fun kidx _ ↦ ?_
    congr 2
    unfold gluingTerm
    simp only [ht, ↓reduceDIte]
    exact frobExtPowerMap_thetaLocal_face D hn γ kidx r.1 (by omega) (p'' - r.1) q
      (p'' - r.1 + q) (by omega) ht _
  · simp only [ht, ↓reduceDIte]
    refine Finset.sum_eq_zero fun kidx _ ↦ ?_
    unfold gluingTerm
    simp only [ht, ↓reduceDIte, map_zero, smul_zero]

private lemma gluing_lhs_v_succ (hn : n < p) (m p'' q' : ℕ)
    (hpq : (p'' + 1) + (q' + 1) = m + 1)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M (p'' + 1)) :
    (-1 : ℤ) ^ (p'' + 1) • frobExtDeriv p k (D.ring γ) q'
        (∑ r : Fin (p'' + 2),
          gluingTerm D hn m (p'' + 1) q' (by omega) c γ r) =
    ∑ r : Fin (p'' + 1),
      if ht : p'' - r.1 + (q' + 1) < n + 1 then
        (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (p'' - r.1 + 1) •
          frobExtDeriv p k (D.ring γ) q'
            (thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
              (p'' - r.1 + (q' + 1)) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
              (p'' - r.1 + 1) q' (backIdx r.1 (p'' - r.1 + 1) (by omega))
              (extPowerMap k (D.ring (γ.front r.1 (by omega)))
                (D.res (Simplex.Sub.front γ r.1 (by omega))) (p'' - r.1 + (q' + 1))
                (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + (q' + 1)) (by omega))
                  (γ.front r.1 (by omega)))))
      else 0 := by
  refine (congrArg _ (congrArg _ (Fin.sum_univ_castSucc _))).trans ?_
  rw [map_add, smul_add]
  have hlast : (-1 : ℤ) ^ (p'' + 1) • frobExtDeriv p k (D.ring γ) q'
      (gluingTerm D hn m (p'' + 1) q' (by omega) c γ (Fin.last (p'' + 1))) = 0 := by
    unfold gluingTerm
    split_ifs with ht
    · have hcoc := isTotCocycle_thetaLocal p hW (D.lift γ) (D.ring γ)
        (D.frobLift γ) (D.isFrobLift γ)
        (p'' + 1 - (Fin.last (p'' + 1)).1 + q')
        (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
        (extPowerMap k (D.ring (γ.front (Fin.last (p'' + 1)).1 (by omega)))
          (D.res (Simplex.Sub.front γ (Fin.last (p'' + 1)).1 (by omega))) _
          (c (BoundedDoubleComplex.totIdx (Fin.last (p'' + 1)).1 _ (by omega))
            (γ.front (Fin.last (p'' + 1)).1 (by omega))))
        0 (q' + 1) (backIdx (Fin.last (p'' + 1)).1 0 (by simp))
      simp only [simpDiffH_zero, simpDiffV_succ, zero_add, pow_zero, one_zsmul] at hcoc
      have hgen : ∀ (s0 : ℕ) (hs0' : s0 = 0) (hrs : (Fin.last (p'' + 1)).1 + s0 = p'' + 1),
          frobExtDeriv p k (D.ring γ) q'
            (thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
              (p'' + 1 - (Fin.last (p'' + 1)).1 + q')
              (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
              s0 q' (backIdx (Fin.last (p'' + 1)).1 s0 hrs)
              (extPowerMap k (D.ring (γ.front (Fin.last (p'' + 1)).1 (by omega)))
                (D.res (Simplex.Sub.front γ (Fin.last (p'' + 1)).1 (by omega))) _
                (c (BoundedDoubleComplex.totIdx (Fin.last (p'' + 1)).1 _ (by omega))
                  (γ.front (Fin.last (p'' + 1)).1 (by omega))))) = 0 := by
        intro s0 hs0' hrs; subst hs0'; exact hcoc
      rw [hgen _ (by simp) (by omega), smul_zero]
    · rw [map_zero, smul_zero]
  refine (congrArg (_ + ·) hlast).trans ((add_zero _).trans ?_)
  refine (congrArg _ (map_sum _ _ _)).trans ((Finset.smul_sum).trans ?_)
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold gluingTerm
  have hstep : ∀ (s t : ℕ) (hs : s = p'' - r.1 + 1) (ht' : t = p'' - r.1 + (q' + 1))
      (hrs : r.1 + s = p'' + 1) (hrt : r.1 + t = m),
      (-1 : ℤ) ^ (p'' + 1) • frobExtDeriv p k (D.ring γ) q'
        (if ht : t < n + 1 then
          thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
            t (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) s q' (backIdx r.1 s hrs)
            (extPowerMap k (D.ring (γ.front r.1 (by omega)))
              (D.res (Simplex.Sub.front γ r.1 (by omega))) t
              (c (BoundedDoubleComplex.totIdx r.1 t hrt) (γ.front r.1 (by omega))))
        else 0) =
      if ht : p'' - r.1 + (q' + 1) < n + 1 then
        (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (p'' - r.1 + 1) •
          frobExtDeriv p k (D.ring γ) q'
            (thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
              (p'' - r.1 + (q' + 1)) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
              (p'' - r.1 + 1) q' (backIdx r.1 (p'' - r.1 + 1) (by omega))
              (extPowerMap k (D.ring (γ.front r.1 (by omega)))
                (D.res (Simplex.Sub.front γ r.1 (by omega))) (p'' - r.1 + (q' + 1))
                (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + (q' + 1)) (by omega))
                  (γ.front r.1 (by omega)))))
      else 0 := by
    intro s t hs ht' hrs hrt
    subst hs; subst ht'
    split_ifs with ht
    · rw [show (-1 : ℤ) ^ (p'' + 1) = (-1 : ℤ) ^ r.1 * (-1 : ℤ) ^ (p'' - r.1 + 1) by
        rw [← pow_add]; congr 1; omega, mul_zsmul]
    · rw [map_zero, smul_zero]
  exact hstep (p'' + 1 - r.castSucc.1) (p'' + 1 - r.castSucc.1 + q')
    (by simp only [Fin.val_castSucc]; omega)
    (by simp only [Fin.val_castSucc]; omega)
    (by simp only [Fin.val_castSucc]; omega)
    (by simp only [Fin.val_castSucc]; omega)

private lemma zsmul_one_smul_add {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (a b : ℕ) (x : M) :
    (-1 : ℤ) ^ a • (-1 : ℤ) ^ (b + 1) • x = (-1 : ℤ) ^ (a + 1 + b) • (1 : R) • x := by
  rw [← mul_zsmul, ← pow_add, show a + (b + 1) = a + 1 + b by omega, one_smul]

private lemma zsmul_succ_one_smul {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (a : ℕ) (x : M) :
    (-1 : ℤ) ^ (a + 1) • (1 : R) • x = - ((-1 : ℤ) ^ a • x) := by
  rw [one_smul, pow_succ, mul_neg_one, neg_zsmul]

private lemma zsmul_sum_univ_succ {G : Type u} [AddCommGroup G] (r S : ℕ) (f : Fin (S + 2) → G) :
    (-1 : ℤ) ^ r • (∑ u : Fin (S + 2), (-1 : ℤ) ^ u.1 • f u) =
      (-1 : ℤ) ^ r • f 0 + ∑ u : Fin (S + 1), (-1 : ℤ) ^ r • (-1 : ℤ) ^ (u.1 + 1) • f u.succ := by
  rw [Fin.sum_univ_succ, smul_add, Fin.val_zero, pow_zero, one_zsmul, Finset.smul_sum]
  rfl

private lemma add_cancel_of_sum_eq_zero {G : Type u} [AddCommGroup G] (L H0 Hgt V : G)
    (h : (H0 + Hgt) + V = 0) : (L + Hgt) + V = L + (-H0) :=
  (add_assoc L Hgt V).trans
    (congrArg (L + ·) (eq_neg_of_add_eq_zero_right ((add_assoc H0 Hgt V).symm.trans h)))

private lemma gluing_comm_term (hn : n < p) (m p'' q : ℕ) (hpq : (p'' + 1) + q = m + 1)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M (p'' + 1)) (r : Fin (p'' + 1))
    (ht : p'' - r.1 + q < n + 1) :
    (∑ kidx : Fin (p'' + 2), (-1 : ℤ) ^ kidx.1 • (if kidx = 0 then D.trans γ else 1) •
      thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
        (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p'' - r.1) q
        ⟨kidx.succAbove ∘ (backIdx r.1 (p'' - r.1) (by omega)).1,
          kidx.strictMono_succAbove.comp (backIdx r.1 (p'' - r.1) (by omega)).2⟩
        (extPowerMap k (D.ring ((γ.face kidx).front r.1 (by omega)))
          (D.res ((Simplex.Sub.front (γ.face kidx) r.1 (by omega)).trans
            (Simplex.Sub.face γ kidx))) (p'' - r.1 + q)
          (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
            ((γ.face kidx).front r.1 (by omega))))) +
    (match q with
      | 0 => 0
      | q' + 1 =>
        (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (p'' - r.1 + 1) •
          frobExtDeriv p k (D.ring γ) q'
            (thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
              (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
              (p'' - r.1 + 1) q' (backIdx r.1 (p'' - r.1 + 1) (by omega))
              (extPowerMap k (D.ring (γ.front r.1 (by omega)))
                (D.res (Simplex.Sub.front γ r.1 (by omega))) (p'' - r.1 + q)
                (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                  (γ.front r.1 (by omega)))))) =
    ∑ j : Fin (r.1 + 2), (-1 : ℤ) ^ j.1 • (if j = 0 then D.trans γ else 1) •
      thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
        (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p'' - r.1) q
        (backIdx (r.1 + 1) (p'' - r.1) (by omega))
        (extPowerMap k (D.ring ((γ.front (r.1 + 1) (by omega)).face j))
          (D.res ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) j).trans
            (Simplex.Sub.front γ (r.1 + 1) (by omega)))) (p'' - r.1 + q)
          (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
            ((γ.front (r.1 + 1) (by omega)).face j))) := by
  let S : ℕ := p'' - r.1
  let T : ℕ := S + q
  let θ := thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
    T (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
  let ω₀ : ⋀[D.ring γ]^T Ω[D.ring γ⁄k] :=
    extPowerMap k (D.ring (γ.front r.1 (by omega)))
      (D.res (Simplex.Sub.front γ r.1 (by omega))) T
      (c (BoundedDoubleComplex.totIdx r.1 T (by dsimp [T, S]; omega))
        (γ.front r.1 (by omega)))
  let Fk : Fin (p'' + 2) → FrobMod p k (D.ring γ) (⋀[D.ring γ]^q Ω[D.ring γ⁄k]) :=
    fun kidx ↦ (-1 : ℤ) ^ kidx.1 • (if kidx = 0 then D.trans γ else 1) •
      θ S q ⟨kidx.succAbove ∘ (backIdx r.1 S (by dsimp [S]; omega)).1,
        kidx.strictMono_succAbove.comp (backIdx r.1 S (by dsimp [S]; omega)).2⟩
        (extPowerMap k (D.ring ((γ.face kidx).front r.1 (by omega)))
          (D.res ((Simplex.Sub.front (γ.face kidx) r.1 (by omega)).trans
            (Simplex.Sub.face γ kidx))) T
          (c (BoundedDoubleComplex.totIdx r.1 T (by dsimp [T, S]; omega))
            ((γ.face kidx).front r.1 (by omega))))
  let Fj : Fin (r.1 + 2) → FrobMod p k (D.ring γ) (⋀[D.ring γ]^q Ω[D.ring γ⁄k]) :=
    fun j ↦ (-1 : ℤ) ^ j.1 • (if j = 0 then D.trans γ else 1) •
      θ S q (backIdx (r.1 + 1) S (by dsimp [S]; omega))
        (extPowerMap k (D.ring ((γ.front (r.1 + 1) (by omega)).face j))
          (D.res ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) j).trans
            (Simplex.Sub.front γ (r.1 + 1) (by omega)))) T
          (c (BoundedDoubleComplex.totIdx r.1 T (by dsimp [T, S]; omega))
            ((γ.front (r.1 + 1) (by omega)).face j)))
  have hres_eq : ∀ {α₁ α₂ : Simplex M r.1} (_ : α₁ = α₂) (h₁ : α₁.Sub γ) (h₂ : α₂.Sub γ),
      extPowerMap k (D.ring α₁) (D.res h₁) T
          (c (BoundedDoubleComplex.totIdx r.1 T (by dsimp [T, S]; omega)) α₁) =
        extPowerMap k (D.ring α₂) (D.res h₂) T
          (c (BoundedDoubleComplex.totIdx r.1 T (by dsimp [T, S]; omega)) α₂) := by
    rintro _ _ rfl _ _; rfl
  have hsplit_k : (∑ kidx : Fin (p'' + 2), Fk kidx) =
      (∑ kidx ∈ Finset.univ.filter (fun k : Fin (p'' + 2) ↦ k.1 ≤ r.1), Fk kidx) +
      (∑ kidx ∈ Finset.univ.filter (fun k : Fin (p'' + 2) ↦ ¬ (k.1 ≤ r.1)), Fk kidx) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ Fk).symm
  have hmatch_le :
      (∑ kidx ∈ Finset.univ.filter (fun k : Fin (p'' + 2) ↦ k.1 ≤ r.1), Fk kidx) =
      ∑ j : Fin (r.1 + 1), Fj j.castSucc := by
    refine (Finset.sum_nbij' (fun j : Fin (r.1 + 1) ↦ (⟨j.1, by omega⟩ : Fin (p'' + 2)))
      (fun kidx ↦ if h : kidx.1 < r.1 + 1 then ⟨kidx.1, h⟩ else 0) ?_ ?_ ?_ ?_ ?_).symm
    · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro _ _; exact Finset.mem_univ _
    · intro j _; apply Fin.ext; simp only [j.2, ↓reduceDIte]
    · intro kidx hkidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkidx
      have hlt : kidx.1 < r.1 + 1 := by omega
      apply Fin.ext; simp only [hlt, ↓reduceDIte]
    · intro j _
      have hite : (if j.castSucc = 0 then D.trans γ else 1) =
          (if (⟨j.1, by omega⟩ : Fin (p'' + 2)) = 0 then D.trans γ else 1) := by
        by_cases hj : j.1 = 0
        · have ha : j.castSucc = 0 := Fin.ext hj
          have hb : (⟨j.1, by omega⟩ : Fin (p'' + 2)) = 0 := Fin.ext hj
          simp only [ha, hb, ↓reduceIte]
        · have ha : j.castSucc ≠ 0 := fun h ↦ hj (congrArg Fin.val h)
          have hb : (⟨j.1, by omega⟩ : Fin (p'' + 2)) ≠ 0 := fun h ↦ hj (congrArg Fin.val h)
          simp only [ha, hb, ↓reduceIte]
      have hidx : backIdx (r.1 + 1) S (by dsimp [S]; omega) =
          ⟨(⟨j.1, by omega⟩ : Fin (p'' + 2)).succAbove ∘ (backIdx r.1 S (by dsimp [S]; omega)).1,
            (⟨j.1, by omega⟩ : Fin (p'' + 2)).strictMono_succAbove.comp
              (backIdx r.1 S (by dsimp [S]; omega)).2⟩ :=
        (succAbove_backIdx_of_le (⟨j.1, by omega⟩ : Fin (p'' + 2)) r.1 S
          (by dsimp [S]; omega) (by change j.1 ≤ r.1; omega)).symm
      have harg := hres_eq (front_face_of_le γ ⟨j.1, by omega⟩ r.1 (by omega)
        (by change j.1 ≤ r.1; omega)).symm
        ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) j.castSucc).trans
          (Simplex.Sub.front γ (r.1 + 1) (by omega)))
        ((Simplex.Sub.front (γ.face ⟨j.1, by omega⟩) r.1 (by omega)).trans
          (Simplex.Sub.face γ ⟨j.1, by omega⟩))
      exact congrArg ((-1 : ℤ) ^ j.1 • ·)
        (congrArg₂ (· • ·) hite (congrArg₂ (fun σ ω ↦ θ S q σ ω) hidx harg))
  have hmatch_gt :
      (∑ kidx ∈ Finset.univ.filter (fun k : Fin (p'' + 2) ↦ ¬ (k.1 ≤ r.1)), Fk kidx) =
      ∑ u : Fin (S + 1), (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (u.1 + 1) •
        θ S q ((backIdx r.1 (S + 1) (by dsimp [S]; omega)).face u.succ) ω₀ := by
    refine (Finset.sum_nbij'
      (fun u : Fin (S + 1) ↦ (⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩ : Fin (p'' + 2)))
      (fun kidx ↦ ⟨kidx.1 - (r.1 + 1), by dsimp [S]; omega⟩) ?_ ?_ ?_ ?_ ?_).symm
    · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
    · intro _ _; exact Finset.mem_univ _
    · intro u _; apply Fin.ext; change r.1 + 1 + u.1 - (r.1 + 1) = u.1; omega
    · intro kidx hkidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hkidx
      apply Fin.ext; change r.1 + 1 + (kidx.1 - (r.1 + 1)) = kidx.1; omega
    · intro u _
      have hne0 : (⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩ : Fin (p'' + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; change r.1 + 1 + u.1 = 0 at this; omega
      have hite : (if (⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩ : Fin (p'' + 2)) = 0
          then D.trans γ else 1) = 1 := by simp only [hne0, ↓reduceIte]
      have hsub : (backIdx r.1 (S + 1) (by dsimp [S]; omega)).face u.succ =
          ⟨(⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩ : Fin (p'' + 2)).succAbove ∘
              (backIdx r.1 S (by dsimp [S]; omega)).1,
            (⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩ : Fin (p'' + 2)).strictMono_succAbove.comp
              (backIdx r.1 S (by dsimp [S]; omega)).2⟩ := by
        have h1 := succAbove_backIdx_of_gt
          (⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩ : Fin (p'' + 2))
          r.1 S (by dsimp [S]; omega) (by change r.1 < r.1 + 1 + u.1; omega)
        have h2 : (⟨r.1 + 1 + u.1 - r.1, by dsimp [S]; omega⟩ : Fin (S + 2)) = u.succ :=
          Fin.ext (by change r.1 + 1 + u.1 - r.1 = u.1 + 1; omega)
        rw [h2] at h1
        exact h1.symm
      have harg := hres_eq (front_face_of_gt γ ⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩ r.1
        (by omega) (by change r.1 < r.1 + 1 + u.1; omega)).symm
        (Simplex.Sub.front γ r.1 (by omega))
        ((Simplex.Sub.front (γ.face ⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩) r.1 (by omega)).trans
          (Simplex.Sub.face γ ⟨r.1 + 1 + u.1, by dsimp [S]; omega⟩))
      exact (zsmul_one_smul_add (R := D.ring γ) r.1 u.1 _).trans
        (congrArg ((-1 : ℤ) ^ (r.1 + 1 + u.1) • ·)
          (congrArg₂ (· • ·) hite.symm (congrArg₂ (fun σ ω ↦ θ S q σ ω) hsub harg)))
  have hFj_last : Fj (Fin.last (r.1 + 1)) =
      - ((-1 : ℤ) ^ r.1 • θ S q ((backIdx r.1 (S + 1) (by dsimp [S]; omega)).face 0) ω₀) := by
    have hne0 : Fin.last (r.1 + 1) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have hite : (if Fin.last (r.1 + 1) = 0 then D.trans γ else 1) = 1 := by
      simp only [hne0, ↓reduceIte]
    have hθ : θ S q (backIdx (r.1 + 1) S (by dsimp [S]; omega))
        (extPowerMap k (D.ring ((γ.front (r.1 + 1) (by omega)).face (Fin.last (r.1 + 1))))
          (D.res ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) (Fin.last (r.1 + 1))).trans
            (Simplex.Sub.front γ (r.1 + 1) (by omega)))) T
          (c (BoundedDoubleComplex.totIdx r.1 T (by dsimp [T, S]; omega))
            ((γ.front (r.1 + 1) (by omega)).face (Fin.last (r.1 + 1))))) =
        θ S q ((backIdx r.1 (S + 1) (by dsimp [S]; omega)).face 0) ω₀ :=
      congrArg₂ (fun σ ω ↦ θ S q σ ω) (backIdx_face_zero r.1 S (by dsimp [S]; omega)).symm
        (hres_eq (front_face_last γ r.1 (by omega))
          ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) (Fin.last (r.1 + 1))).trans
            (Simplex.Sub.front γ (r.1 + 1) (by omega)))
          (Simplex.Sub.front γ r.1 (by omega)))
    exact (congrArg ((-1 : ℤ) ^ (r.1 + 1) • ·) (congrArg₂ (· • ·) hite hθ)).trans
      (zsmul_succ_one_smul (R := D.ring γ) r.1 _)
  have hcoc := isTotCocycle_thetaLocal p hW (D.lift γ) (D.ring γ)
    (D.frobLift γ) (D.isFrobLift γ)
    T (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) ω₀
    (S + 1) q (backIdx r.1 (S + 1) (by dsimp [S]; omega))
  have hH_exp : (-1 : ℤ) ^ r.1 •
      simpDiffH (fun s' q' σ ↦ θ s' q' σ ω₀) (S + 1) q
        (backIdx r.1 (S + 1) (by dsimp [S]; omega)) =
      (-1 : ℤ) ^ r.1 • θ S q ((backIdx r.1 (S + 1) (by dsimp [S]; omega)).face 0) ω₀ +
      ∑ u : Fin (S + 1), (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (u.1 + 1) •
        θ S q ((backIdx r.1 (S + 1) (by dsimp [S]; omega)).face u.succ) ω₀ :=
    (congrArg ((-1 : ℤ) ^ r.1 • ·)
      ((simpDiffH_succ _ _ _ _).trans (simpCechDiff_apply _ _))).trans
      (zsmul_sum_univ_succ r.1 S fun u ↦ θ S q ((backIdx r.1 (S + 1) (by dsimp [S]; omega)).face u)
        ω₀)
  let V0 : FrobMod p k (D.ring γ) (⋀[D.ring γ]^q Ω[D.ring γ⁄k]) :=
    match q with
    | 0 => 0
    | q' + 1 =>
      (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (S + 1) •
        frobExtDeriv p k (D.ring γ) q'
          (θ (S + 1) q' (backIdx r.1 (S + 1) (by dsimp [S]; omega)) ω₀)
  have hV_exp : (-1 : ℤ) ^ r.1 •
      simpDiffV (fun s' q' σ ↦ θ s' q' σ ω₀) (S + 1) q
        (backIdx r.1 (S + 1) (by dsimp [S]; omega)) = V0 := by
    cases q with
    | zero => exact (congrArg _ (simpDiffV_zero _ _ _)).trans (smul_zero _)
    | succ q' => exact congrArg ((-1 : ℤ) ^ r.1 • ·) (simpDiffV_succ _ _ _ _)
  have hsum0 :
      ((-1 : ℤ) ^ r.1 • θ S q ((backIdx r.1 (S + 1) (by dsimp [S]; omega)).face 0) ω₀ +
        ∑ u : Fin (S + 1), (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (u.1 + 1) •
          θ S q ((backIdx r.1 (S + 1) (by dsimp [S]; omega)).face u.succ) ω₀) + V0 = 0 :=
    (congrArg₂ (· + ·) hH_exp.symm hV_exp.symm).trans
      ((smul_add _ _ _).symm.trans ((congrArg _ hcoc).trans (smul_zero _)))
  have hLHS := congrArg (· + V0) (hsplit_k.trans (congrArg₂ (· + ·) hmatch_le hmatch_gt))
  have hRHS := (Fin.sum_univ_castSucc Fj).trans
    (congrArg ((∑ j : Fin (r.1 + 1), Fj j.castSucc) + ·) hFj_last)
  exact hLHS.trans ((add_cancel_of_sum_eq_zero _ _ _ _ hsum0).trans hRHS.symm)

private lemma gluing_comm_aux (hn : n < p) (m p'' q : ℕ) (hpq : (p'' + 1) + q = m + 1)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M (p'' + 1)) :
    (∑ kidx : Fin (p'' + 2), (-1 : ℤ) ^ kidx.1 •
      (if kidx = 0 then D.trans γ else 1) •
      D.frobExtPowerMap (Simplex.Sub.face γ kidx) q
        (∑ r : Fin (p'' + 1), gluingTerm D hn m p'' q (by omega) c (γ.face kidx) r)) +
      (match q with
        | 0 => 0
        | q' + 1 =>
          (-1 : ℤ) ^ (p'' + 1) • frobExtDeriv p k (D.ring γ) q'
            (∑ r : Fin (p'' + 2),
              gluingTerm D hn m (p'' + 1) q' (by omega) c γ r)) =
    ∑ r : Fin (p'' + 2),
      gluingTerm D hn (m + 1) (p'' + 1) q hpq (D.zeroDiffComplex.tot.d m c) γ r := by
  let vLHS : FrobMod p k (D.ring γ) (⋀[D.ring γ]^q Ω[D.ring γ⁄k]) :=
    match q with
    | 0 => 0
    | q' + 1 =>
      (-1 : ℤ) ^ (p'' + 1) • frobExtDeriv p k (D.ring γ) q'
        (∑ r : Fin (p'' + 2),
          gluingTerm D hn m (p'' + 1) q' (by omega) c γ r)
  let vTerm (r : Fin (p'' + 1)) :
      FrobMod p k (D.ring γ) (⋀[D.ring γ]^q Ω[D.ring γ⁄k]) :=
    match hq : q with
    | 0 => 0
    | q' + 1 =>
      if ht : p'' - r.1 + (q' + 1) < n + 1 then
        (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (p'' - r.1 + 1) •
          frobExtDeriv p k (D.ring γ) q'
            (thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
              (p'' - r.1 + (q' + 1)) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
              (p'' - r.1 + 1) q' (backIdx r.1 (p'' - r.1 + 1) (by omega))
              (extPowerMap k (D.ring (γ.front r.1 (by omega)))
                (D.res (Simplex.Sub.front γ r.1 (by omega))) (p'' - r.1 + (q' + 1))
                (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + (q' + 1)) (by omega))
                  (γ.front r.1 (by omega)))))
      else 0
  have hV : vLHS = ∑ r : Fin (p'' + 1), vTerm r := by
    cases q with
    | zero => simp only [vLHS, vTerm, Finset.sum_const_zero]
    | succ q' => exact gluing_lhs_v_succ D hn m p'' q' hpq c γ
  change _ + vLHS = _
  refine (congrArg₂ (· + ·) (gluing_lhs_h D hn m p'' q hpq c γ) hV).trans ?_
  refine (Finset.sum_add_distrib.symm).trans ?_
  refine Eq.trans ?_ (gluing_rhs_split D hn m p'' q hpq c γ).symm
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases ht : p'' - r.1 + q < n + 1
  · have hvTerm : vTerm r = match q with
        | 0 => 0
        | q' + 1 =>
          (-1 : ℤ) ^ r.1 • (-1 : ℤ) ^ (p'' - r.1 + 1) •
            frobExtDeriv p k (D.ring γ) q'
              (thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
                (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
                (p'' - r.1 + 1) q' (backIdx r.1 (p'' - r.1 + 1) (by omega))
                (extPowerMap k (D.ring (γ.front r.1 (by omega)))
                  (D.res (Simplex.Sub.front γ r.1 (by omega))) (p'' - r.1 + q)
                  (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                    (γ.front r.1 (by omega))))) := by
      cases q with
      | zero => rfl
      | succ q' => dsimp only [vTerm]; simp only [ht, ↓reduceDIte]
    have hL : (if ht' : p'' - r.1 + q < n + 1 then
          ∑ kidx : Fin (p'' + 2), (-1 : ℤ) ^ kidx.1 • (if kidx = 0 then D.trans γ else 1) •
            thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
              (p'' - r.1 + q) (lt_of_lt_of_le ht' (Nat.succ_le_of_lt hn)) (p'' - r.1) q
              ⟨kidx.succAbove ∘ (backIdx r.1 (p'' - r.1) (by omega)).1,
                kidx.strictMono_succAbove.comp (backIdx r.1 (p'' - r.1) (by omega)).2⟩
              (extPowerMap k (D.ring ((γ.face kidx).front r.1 (by omega)))
                (D.res ((Simplex.Sub.front (γ.face kidx) r.1 (by omega)).trans
                  (Simplex.Sub.face γ kidx))) (p'' - r.1 + q)
                (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                  ((γ.face kidx).front r.1 (by omega))))
        else 0) =
        ∑ kidx : Fin (p'' + 2), (-1 : ℤ) ^ kidx.1 • (if kidx = 0 then D.trans γ else 1) •
          thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
            (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p'' - r.1) q
            ⟨kidx.succAbove ∘ (backIdx r.1 (p'' - r.1) (by omega)).1,
              kidx.strictMono_succAbove.comp (backIdx r.1 (p'' - r.1) (by omega)).2⟩
            (extPowerMap k (D.ring ((γ.face kidx).front r.1 (by omega)))
              (D.res ((Simplex.Sub.front (γ.face kidx) r.1 (by omega)).trans
                (Simplex.Sub.face γ kidx))) (p'' - r.1 + q)
              (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                ((γ.face kidx).front r.1 (by omega)))) :=
      dite_eq_left_of_eq_true (eq_true ht)
    have hR : (if ht' : p'' - r.1 + q < n + 1 then
          ∑ j : Fin (r.1 + 2), (-1 : ℤ) ^ j.1 • (if j = 0 then D.trans γ else 1) •
            thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
              (p'' - r.1 + q) (lt_of_lt_of_le ht' (Nat.succ_le_of_lt hn)) (p'' - r.1) q
              (backIdx (r.1 + 1) (p'' - r.1) (by omega))
              (extPowerMap k (D.ring ((γ.front (r.1 + 1) (by omega)).face j))
                (D.res ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) j).trans
                  (Simplex.Sub.front γ (r.1 + 1) (by omega)))) (p'' - r.1 + q)
                (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                  ((γ.front (r.1 + 1) (by omega)).face j)))
        else 0) =
        ∑ j : Fin (r.1 + 2), (-1 : ℤ) ^ j.1 • (if j = 0 then D.trans γ else 1) •
          thetaLocal p hW (D.lift γ) (D.ring γ) (D.frobLift γ) (D.isFrobLift γ)
            (p'' - r.1 + q) (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn)) (p'' - r.1) q
            (backIdx (r.1 + 1) (p'' - r.1) (by omega))
            (extPowerMap k (D.ring ((γ.front (r.1 + 1) (by omega)).face j))
              (D.res ((Simplex.Sub.face (γ.front (r.1 + 1) (by omega)) j).trans
                (Simplex.Sub.front γ (r.1 + 1) (by omega)))) (p'' - r.1 + q)
              (c (BoundedDoubleComplex.totIdx r.1 (p'' - r.1 + q) (by omega))
                ((γ.front (r.1 + 1) (by omega)).face j))) :=
      dite_eq_left_of_eq_true (eq_true ht)
    exact (congrArg₂ (· + ·) hL hvTerm).trans
      ((gluing_comm_term D hn m p'' q hpq c γ r ht).trans hR.symm)
  · have hvTerm0 : vTerm r = 0 := by
      cases q with
      | zero => rfl
      | succ q' => dsimp only [vTerm]; simp only [ht, ↓reduceDIte]
    have hdite0 : ∀ (f : p'' - r.1 + q < n + 1 →
        FrobMod p k (D.ring γ) (⋀[D.ring γ]^q Ω[D.ring γ⁄k])),
        (if ht' : p'' - r.1 + q < n + 1 then f ht' else 0) = 0 :=
      fun _ ↦ dite_eq_right_of_eq_false (eq_false ht)
    exact (congrArg₂ (· + ·) (hdite0 _) hvTerm0).trans ((add_zero 0).trans (hdite0 _).symm)

private def gluingMap (hn : n < p) (m : ℕ) :
    D.zeroDiffComplex.tot.obj m →ₗ[k] D.deRhamComplex.tot.obj m where
  toFun c pq γ :=
    ∑ r : Fin (pq.1.1.1 + 1), gluingTerm D hn m pq.1.1.1 pq.1.2.1 pq.2 c γ r
  map_add' c₁ c₂ := by
    funext pq γ
    change ∑ r : Fin (pq.1.1.1 + 1), gluingTerm D hn m pq.1.1.1 pq.1.2.1 pq.2 (c₁ + c₂) γ r =
      (∑ r : Fin (pq.1.1.1 + 1), gluingTerm D hn m pq.1.1.1 pq.1.2.1 pq.2 c₁ γ r) +
      (∑ r : Fin (pq.1.1.1 + 1), gluingTerm D hn m pq.1.1.1 pq.1.2.1 pq.2 c₂ γ r)
    simp only [gluingTerm_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext pq γ
    change ∑ r : Fin (pq.1.1.1 + 1), gluingTerm D hn m pq.1.1.1 pq.1.2.1 pq.2 (a • c) γ r =
      a • ∑ r : Fin (pq.1.1.1 + 1), gluingTerm D hn m pq.1.1.1 pq.1.2.1 pq.2 c γ r
    simp only [gluingTerm_smul, Finset.smul_sum]

private lemma gluing_comm_zero_succ (hn : n < p) (m q' : ℕ) (hpq : 0 + (q' + 1) = m + 1)
    (c : D.zeroDiffComplex.tot.obj m) (γ : Simplex M 0) :
    D.deRhamComplex.tot.d m (D.gluingMap hn m c)
        (BoundedDoubleComplex.totIdx 0 (q' + 1) hpq) γ =
      ∑ r : Fin 1,
        gluingTerm D hn (m + 1) 0 (q' + 1) hpq (D.zeroDiffComplex.tot.d m c) γ r := by
  have hRHS : (∑ r : Fin 1,
      gluingTerm D hn (m + 1) 0 (q' + 1) hpq (D.zeroDiffComplex.tot.d m c) γ r) = 0 := by
    refine (Fin.sum_univ_one _).trans ?_
    refine gluingTerm_zero_of_eq D hn (m + 1) 0 (q' + 1) hpq _ γ 0 ?_
    have hd0 : ∀ (t : ℕ) (h0t : 0 + t = m + 1),
        D.zeroDiffComplex.tot.d m c (BoundedDoubleComplex.totIdx 0 t h0t)
          (γ.front 0 le_rfl) = 0 := by
      intro t h0t
      cases t with
      | zero => omega
      | succ t' => rw [BoundedDoubleComplex.tot_d_apply_zero_succ]; rfl
    exact hd0 (0 - (0 : Fin 1).1 + (q' + 1)) (by omega)
  refine Eq.trans ?_ hRHS.symm
  rw [BoundedDoubleComplex.tot_d_apply_zero_succ]
  change frobExtDeriv p k (D.ring γ) q'
      (∑ r : Fin 1, gluingTerm D hn m 0 q' (by omega) c γ r) = 0
  refine (congrArg (frobExtDeriv p k (D.ring γ) q') (Fin.sum_univ_one _)).trans ?_
  unfold gluingTerm
  split_ifs with ht
  · have hcoc := isTotCocycle_thetaLocal p hW (D.lift γ) (D.ring γ)
      (D.frobLift γ) (D.isFrobLift γ) (0 + q')
      (lt_of_lt_of_le ht (Nat.succ_le_of_lt hn))
      (extPowerMap k (D.ring (γ.front 0 le_rfl))
        (D.res (Simplex.Sub.front γ 0 le_rfl)) (0 + q')
        (c (BoundedDoubleComplex.totIdx 0 (0 + q') (by omega)) (γ.front 0 le_rfl)))
      0 (q' + 1) (backIdx 0 0 rfl)
    simp only [simpDiffH_zero, simpDiffV_succ, zero_add, pow_zero, one_zsmul] at hcoc
    exact hcoc
  · exact map_zero _

/-- The Deligne–Illusie gluing morphism `Ψ : Tot(D₀) ⟶ Tot(D₁)` assembled from `thetaLocal`. -/
def gluingHom (hn : n < p) :
    BoundedComplex.Hom D.zeroDiffComplex.tot D.deRhamComplex.tot where
  f := D.gluingMap hn
  comm m c := by
    funext ⟨⟨⟨p', hp'⟩, ⟨q, hq⟩⟩, hpq⟩ γ
    dsimp only at hpq
    cases p' with
    | zero =>
      cases q with
      | zero => omega
      | succ q' => exact gluing_comm_zero_succ D hn m q' hpq c γ
    | succ p'' =>
      cases q with
      | zero =>
        change D.deRhamComplex.tot.d m (D.gluingMap hn m c)
            (BoundedDoubleComplex.totIdx (p'' + 1) 0 hpq) γ =
          ∑ r : Fin (p'' + 2),
            gluingTerm D hn (m + 1) (p'' + 1) 0 hpq (D.zeroDiffComplex.tot.d m c) γ r
        rw [BoundedDoubleComplex.tot_d_apply_succ_zero]
        have haux := gluing_comm_aux D hn m p'' 0 hpq c γ
        rw [add_zero] at haux
        exact haux
      | succ q' =>
        change D.deRhamComplex.tot.d m (D.gluingMap hn m c)
            (BoundedDoubleComplex.totIdx (p'' + 1) (q' + 1) hpq) γ =
          ∑ r : Fin (p'' + 2),
            gluingTerm D hn (m + 1) (p'' + 1) (q' + 1) hpq (D.zeroDiffComplex.tot.d m c) γ r
        rw [BoundedDoubleComplex.tot_d_apply_succ_succ]
        exact gluing_comm_aux D hn m p'' (q' + 1) hpq c γ

lemma isLowerTriangular_gluingHom (hn : n < p) :
    BoundedDoubleComplex.IsLowerTriangular (D.gluingHom hn) := by
  intro m p₀ c hc p' q hpq hlt
  change (fun γ : Simplex M p' ↦
    ∑ r : Fin (p' + 1), gluingTerm D hn m p' q hpq c γ r) = 0
  funext γ
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  refine gluingTerm_zero_of_eq D hn m p' q hpq c γ r ?_
  exact congrFun (hc r.1 (p' - r.1 + q) (by omega) (by omega)) (γ.front r.1 (by omega))

private lemma isQuasiIso_pi {R' : Type u} [CommRing R'] {ι : Type*}
    {Ri : ι → Type u} [∀ i, CommRing (Ri i)] {N₁ N₂ : ℕ}
    {C₁ : BoundedComplex R' N₁} {C₂ : BoundedComplex R' N₂}
    {F₁ : ∀ i, BoundedComplex (Ri i) N₁} {F₂ : ∀ i, BoundedComplex (Ri i) N₂}
    (e₁ : ∀ q, C₁.obj q ≃+ ∀ i : ι, (F₁ i).obj q)
    (e₂ : ∀ q, C₂.obj q ≃+ ∀ i : ι, (F₂ i).obj q)
    (hd₁ : ∀ q x i, e₁ (q + 1) (C₁.d q x) i = (F₁ i).d q (e₁ q x i))
    (hd₂ : ∀ q x i, e₂ (q + 1) (C₂.d q x) i = (F₂ i).d q (e₂ q x i))
    (φ : BoundedComplex.Hom C₁ C₂) (ψ : ∀ i, BoundedComplex.Hom (F₁ i) (F₂ i))
    (hcompat : ∀ q x i, e₂ q (φ.f q x) i = (ψ i).f q (e₁ q x i))
    (hqiso : ∀ i, BoundedComplex.IsQuasiIso (ψ i)) :
    BoundedComplex.IsQuasiIso φ := by
  have hpiCohom : ∀ {N : ℕ} (C : BoundedComplex R' N) (F : ∀ i, BoundedComplex (Ri i) N)
      (e : ∀ q, C.obj q ≃+ ∀ i, (F i).obj q)
      (hd : ∀ q x i, e (q + 1) (C.d q x) i = (F i).d q (e q x i)) (q : ℕ),
      ∃ E : C.cohom q ≃+ ∀ i, (F i).cohom q,
        ∀ (x : C.obj q) (hx : C.d q x = 0) (i : ι),
          E (C.cohomMk q x hx) i = (F i).cohomMk q (e q x i) (by rw [← hd, hx, map_zero]; rfl) := by
    intro N C F e hd q
    let toQ : LinearMap.ker (C.d q) →+ ∀ i, (F i).cohom q :=
      { toFun := fun ⟨x, hx⟩ i ↦
          (F i).cohomMk q (e q x i) (by rw [← hd, LinearMap.mem_ker.mp hx, map_zero]; rfl)
        map_zero' := funext fun i ↦ by
          change (F i).cohomMk q (e q 0 i) _ = 0
          have h0 : e q 0 i = 0 := congrFun (map_zero (e q)) i
          change Submodule.Quotient.mk _ = (0 : (F i).cohom q)
          rw [Submodule.Quotient.mk_eq_zero]
          have : (⟨e q 0 i, by
              rw [LinearMap.mem_ker, ← hd, map_zero, map_zero]; rfl⟩ :
              LinearMap.ker ((F i).d q)) = 0 := Subtype.ext h0
          rw [this]; exact zero_mem _
        map_add' := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          funext i
          change Submodule.Quotient.mk (p := (F i).bdry q) _ =
            Submodule.Quotient.mk (p := (F i).bdry q) _ +
              Submodule.Quotient.mk (p := (F i).bdry q) _
          rw [← Submodule.Quotient.mk_add]
          apply congrArg Submodule.Quotient.mk; apply Subtype.ext
          exact congrFun (map_add (e q) x y) i }
    have hle : ∀ z ∈ (C.bdry q).toAddSubgroup, toQ z = 0 := by
      intro ⟨x, hx⟩ hmem
      funext i
      cases q with
      | zero =>
        rw [Submodule.mem_toAddSubgroup, BoundedComplex.bdry_zero, Submodule.mem_bot] at hmem
        have hx0 : x = 0 := congrArg Subtype.val hmem
        change (F i).cohomMk 0 (e 0 x i)
            (by rw [← hd, LinearMap.mem_ker.mp hx, map_zero]; rfl) = 0
        rw [BoundedComplex.cohomMk_eq_zero_zero, hx0, map_zero]; rfl
      | succ q' =>
        rw [Submodule.mem_toAddSubgroup, BoundedComplex.mem_bdry_succ] at hmem
        obtain ⟨y, hy⟩ := hmem
        change (F i).cohomMk (q' + 1) (e (q' + 1) x i)
            (by rw [← hd, LinearMap.mem_ker.mp hx, map_zero]; rfl) = 0
        rw [BoundedComplex.cohomMk_eq_zero_succ]
        exact ⟨e q' y i, by rw [← hd, hy]⟩
    let fwd : C.cohom q →+ ∀ i, (F i).cohom q :=
      QuotientAddGroup.lift (C.bdry q).toAddSubgroup toQ hle
    have hbij : Function.Bijective fwd := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro c hc
        obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        have hx' : C.d q x = 0 := LinearMap.mem_ker.mp hx
        change C.cohomMk q x hx' = 0
        cases q with
        | zero =>
          rw [BoundedComplex.cohomMk_eq_zero_zero]
          apply (e 0).injective; rw [map_zero]; funext i
          have h0 : (F i).cohomMk 0 (e 0 x i)
              (by rw [← hd, hx', map_zero]; rfl) = 0 := congrFun hc i
          exact (BoundedComplex.cohomMk_eq_zero_zero _ _ _).mp h0
        | succ q' =>
          rw [BoundedComplex.cohomMk_eq_zero_succ]
          have hex : ∀ i, ∃ yi : (F i).obj q', (F i).d q' yi = e (q' + 1) x i := fun i ↦ by
            have h0 : (F i).cohomMk (q' + 1) (e (q' + 1) x i)
                (by rw [← hd, hx', map_zero]; rfl) = 0 := congrFun hc i
            exact (BoundedComplex.cohomMk_eq_zero_succ _ _ _ _).mp h0
          choose yi hyi using hex
          refine ⟨(e q').symm yi, (e (q' + 1)).injective ?_⟩
          funext i
          rw [hd, (e q').apply_symm_apply, hyi]
      · intro f
        have hrep : ∀ i, ∃ z : LinearMap.ker ((F i).d q), Submodule.Quotient.mk z = f i :=
          fun i ↦ Submodule.Quotient.mk_surjective _ (f i)
        choose z hz using hrep
        let x : C.obj q := (e q).symm (fun i ↦ (z i).1)
        have hx : C.d q x = 0 := by
          apply (e (q + 1)).injective; rw [map_zero]; funext i
          rw [hd, (e q).apply_symm_apply]
          exact LinearMap.mem_ker.mp (z i).2
        refine ⟨C.cohomMk q x hx, funext fun i ↦ ?_⟩
        change (F i).cohomMk q (e q x i) (by rw [← hd, hx, map_zero]; rfl) = f i
        rw [← hz i]
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        exact congrFun ((e q).apply_symm_apply _) i
    exact ⟨AddEquiv.ofBijective fwd hbij, fun _ _ _ ↦ rfl⟩
  intro q
  obtain ⟨E₁, hE₁⟩ := hpiCohom C₁ F₁ e₁ hd₁ q
  obtain ⟨E₂, hE₂⟩ := hpiCohom C₂ F₂ e₂ hd₂ q
  have hsq : ∀ c, E₂ (BoundedComplex.cohomMap φ q c) =
      fun i ↦ BoundedComplex.cohomMap (ψ i) q (E₁ c i) := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hx' : C₁.d q x = 0 := LinearMap.mem_ker.mp hx
    funext i
    change E₂ (BoundedComplex.cohomMap φ q (C₁.cohomMk q x hx')) i =
      BoundedComplex.cohomMap (ψ i) q (E₁ (C₁.cohomMk q x hx') i)
    rw [BoundedComplex.cohomMap_mk, hE₂, hE₁, BoundedComplex.cohomMap_mk]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext
    exact hcompat q x i
  have hbij_pi : Function.Bijective (fun f : ∀ i, (F₁ i).cohom q ↦
      fun i ↦ BoundedComplex.cohomMap (ψ i) q (f i)) := by
    constructor
    · intro f g hfg; funext i; exact (hqiso i q).1 (congrFun hfg i)
    · intro g
      choose fi hfi using fun i ↦ (hqiso i q).2 (g i)
      exact ⟨fi, funext hfi⟩
  have heq : (BoundedComplex.cohomMap φ q : C₁.cohom q → C₂.cohom q) =
      E₂.symm ∘ (fun f i ↦ BoundedComplex.cohomMap (ψ i) q (f i)) ∘ E₁ := by
    funext c
    apply E₂.injective
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
    exact hsq c
  rw [heq]
  exact E₂.symm.bijective.comp (hbij_pi.comp E₁.bijective)

/-- **Deligne–Illusie Gluing Quasi-Isomorphism**: for `n < p`, `D.gluingHom hn` is a
quasi-isomorphism `Tot(D₀) ⟶ Tot(D₁)`. -/
theorem isQuasiIso_gluingHom (hn : n < p) :
    BoundedComplex.IsQuasiIso (D.gluingHom hn) := by
  refine BoundedDoubleComplex.isQuasiIso_of_lowerTriangular (D.gluingHom hn)
    (D.isLowerTriangular_gluingHom hn) fun r ↦ ?_
  let F₁ : ∀ α : Simplex M r, BoundedComplex (D.ring α) (n + 1) := fun α ↦
    zeroDiffOmegaComplex k (D.ring α) (n + 1)
      (subsingleton_exteriorPower_of_etale_poly k n (D.ring α))
  let F₂ : ∀ α : Simplex M r, BoundedComplex (D.ring α) (n + 1) := fun α ↦
    frobDeRhamComplex p k (D.ring α) (n + 1)
      (subsingleton_exteriorPower_of_etale_poly k n (D.ring α))
  let ψ : ∀ α : Simplex M r, BoundedComplex.Hom (F₁ α) (F₂ α) := fun α ↦
    liftPhiComplex p k W₂ hW n (D.lift α) (D.ring α)
      (D.frobLift α (Fin.last r)) (D.isFrobLift α (Fin.last r))
  refine isQuasiIso_pi (Ri := fun α : Simplex M r ↦ D.ring α) (F₁ := F₁) (F₂ := F₂)
    (fun _ ↦ AddEquiv.refl _) (fun _ ↦ AddEquiv.refl _)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (BoundedDoubleComplex.diagColMap (D.gluingHom hn) (D.isLowerTriangular_gluingHom hn) r)
    ψ (fun q c α ↦ ?_) (fun α ↦ isQuasiIso_liftPhiComplex p k W₂ hW n (D.lift α) (D.ring α)
      (D.frobLift α (Fin.last r)) (D.isFrobLift α (Fin.last r)))
  have h1 : ((BoundedDoubleComplex.diagColMap (D.gluingHom hn)
      (D.isLowerTriangular_gluingHom hn) r).f q c) α =
    (D.gluingHom hn).f (r + q) (D.zeroDiffComplex.singleTot r q rfl c)
      (BoundedDoubleComplex.totIdx r q rfl) α :=
    congrFun (BoundedDoubleComplex.diagColMap_f (D.gluingHom hn)
      (D.isLowerTriangular_gluingHom hn) r q c) α
  have h2 : (ψ α).f q (c α) = liftPhi p hW (D.lift α) (D.ring α)
      (D.frobLift α (Fin.last r)) (D.isFrobLift α (Fin.last r)) q (c α) :=
    liftPhiComplex_f p k W₂ hW n (D.lift α) (D.ring α)
      (D.frobLift α (Fin.last r)) (D.isFrobLift α (Fin.last r)) q (c α)
  change ((BoundedDoubleComplex.diagColMap (D.gluingHom hn)
      (D.isLowerTriangular_gluingHom hn) r).f q c) α = (ψ α).f q (c α)
  refine h1.trans (Eq.trans ?_ h2.symm)
  change ∑ r₀ : Fin (r + 1),
      gluingTerm D hn (r + q) r q rfl (D.zeroDiffComplex.singleTot r q rfl c) α r₀ = _
  rw [Fin.sum_univ_castSucc]
  have hlt0 : (∑ r₀ : Fin r, gluingTerm D hn (r + q) r q rfl
      (D.zeroDiffComplex.singleTot r q rfl c) α r₀.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
    refine gluingTerm_zero_of_eq D hn (r + q) r q rfl _ α r₀.castSucc ?_
    exact congrFun (D.zeroDiffComplex.singleTot_ne r q rfl r₀.1 (r - r₀.1 + q) (by omega)
      (by omega) c) _
  rw [hlt0, zero_add]
  by_cases hq : q < n + 1
  · unfold gluingTerm
    have hs0 : r - (Fin.last r).1 = 0 := by simp
    have hq' : r - (Fin.last r).1 + q < n + 1 := by simpa [hs0] using hq
    simp only [hq', ↓reduceDIte]
    have hstep : ∀ (s0 : ℕ) (hs0' : s0 = 0) (hrs : r + s0 = r)
        (hsq : s0 + q < n + 1) (hrsq : r + (s0 + q) = r + q),
        thetaLocal p hW (D.lift α) (D.ring α) (D.frobLift α) (D.isFrobLift α)
          (s0 + q) (lt_of_lt_of_le hsq (Nat.succ_le_of_lt hn)) s0 q (backIdx r s0 hrs)
          (extPowerMap k (D.ring (α.front r le_rfl))
            (D.res (Simplex.Sub.front α r le_rfl)) (s0 + q)
            (D.zeroDiffComplex.singleTot r q rfl c
              (BoundedDoubleComplex.totIdx r (s0 + q) hrsq) (α.front r le_rfl))) =
        liftPhi p hW (D.lift α) (D.ring α) (D.frobLift α (Fin.last r))
          (D.isFrobLift α (Fin.last r)) q (c α) := by
      intro s0 hs0' hrs hsq hrsq
      subst hs0'
      have h0q : 0 + q = q := Nat.zero_add q
      have harg : extPowerMap k (D.ring (α.front r le_rfl))
            (D.res (Simplex.Sub.front α r le_rfl)) q
            (D.zeroDiffComplex.singleTot r q rfl c
              (BoundedDoubleComplex.totIdx r q rfl) (α.front r le_rfl)) = c α := by
        let c' : D.zeroDiffComplex.obj r q := c
        have hself : D.zeroDiffComplex.singleTot r q rfl c'
            (BoundedDoubleComplex.totIdx r q rfl) = c' :=
          D.zeroDiffComplex.singleTot_self r q rfl c'
        rw [show D.zeroDiffComplex.singleTot r q rfl c
            (BoundedDoubleComplex.totIdx r q rfl) (α.front r le_rfl) =
            c (α.front r le_rfl) from congrFun hself (α.front r le_rfl)]
        have hfront : α.front r le_rfl = α := Simplex.front_self α
        have hres : ∀ (β : Simplex M r) (hβα : β = α) (hsub : β.Sub α),
            extPowerMap k (D.ring β) (D.res hsub) q (c β) = c α := by
          rintro β rfl hsub
          exact D.extPowerMap_res_refl β q (c β)
        exact hres (α.front r le_rfl) hfront _
      have hgen : ∀ (t : ℕ) (ht0 : t = q) (htp : t < n + 1) (hrt : r + t = r + q),
          thetaLocal p hW (D.lift α) (D.ring α) (D.frobLift α) (D.isFrobLift α)
            t (lt_of_lt_of_le htp (Nat.succ_le_of_lt hn)) 0 q (backIdx r 0 hrs)
            (extPowerMap k (D.ring (α.front r le_rfl))
              (D.res (Simplex.Sub.front α r le_rfl)) t
              (D.zeroDiffComplex.singleTot r q rfl c
                (BoundedDoubleComplex.totIdx r t hrt) (α.front r le_rfl))) =
          liftPhi p hW (D.lift α) (D.ring α) (D.frobLift α (Fin.last r))
            (D.isFrobLift α (Fin.last r)) q (c α) := by
        intro t ht0 htp hrt
        subst ht0
        rw [backIdx_zero, harg, thetaLocal_zero_single]
      exact hgen (0 + q) h0q hsq hrsq
    exact hstep (r - (Fin.last r).1) hs0 (by simp) hq' (by omega)
  · have _ : Subsingleton (⋀[D.ring α]^q Ω[D.ring α⁄k]) :=
      subsingleton_exteriorPower_of_etale_poly k n (D.ring α) q (not_lt.mp hq)
    exact FrobMod.ext (Subsingleton.elim _ _)

/-- **Deligne–Illusie Row-Cohomology Dimension Bound**: for `n < p` and finite-dimensional row
cohomologies, the sum of twisted Hodge numbers is bounded by the sum of Frobenius-twisted Hodge
numbers:
`∑_{q ≤ m} dim_k H^{m - q}(D₀^{•, q}) ≤ ∑_{q ≤ m} dim_k H^{m - q}(D₁^{•, q})`. -/
theorem sum_finrank_row_le (hn : n < p)
    (hfin₀ : ∀ q r, FiniteDimensional k ((D.zeroDiffComplex.rowComplex q).cohom r))
    (hfin₁ : ∀ q r, FiniteDimensional k ((D.deRhamComplex.rowComplex q).cohom r)) (m : ℕ) :
    ∑ q ∈ Finset.range (m + 1),
        Module.finrank k ((D.zeroDiffComplex.rowComplex q).cohom (m - q)) ≤
      ∑ q ∈ Finset.range (m + 1),
        Module.finrank k ((D.deRhamComplex.rowComplex q).cohom (m - q)) := by
  rw [← finrank_tot_eq_sum_row_of_dv_zero D.zeroDiffComplex (fun _ _ ↦ rfl) hfin₀ m]
  have heq : Module.finrank k (D.zeroDiffComplex.tot.cohom m) =
      Module.finrank k (D.deRhamComplex.tot.cohom m) :=
    (LinearEquiv.ofBijective (BoundedComplex.cohomMap (D.gluingHom hn) m)
      (D.isQuasiIso_gluingHom hn m)).finrank_eq
  rw [heq]
  exact (BoundedDoubleComplex.finrank_tot_le_sum_row D.deRhamComplex hfin₁ m).2

end SimplicialFrobCover

end

end AlgebraicGeometry
