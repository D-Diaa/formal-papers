module

public import PaperLib.NumberTheory.LSeries.SubringZeta.CotangentFull

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Liu's Tail Projection, Lattice Enlargement $\tau(L)$, and Ideal-Quotient Subring

This module formalizes Liu's ideal-quotient construction on irreducible subrings of
$\mathbb{Z}^{n+2} = (\mathrm{Fin}\ (n + 2) \to \mathbb{Z})$:

1. **Tail projection and $\tau$-enlargement (`Subring.projTailRingHom`, `Subring.tauSubring`,
   `Subring.invPMultipleSubgroup`)**: coordinate projection $\pi : \mathbb{Z}^{n+1} \to
   \mathbb{Z}^n$ dropping coordinate $0$, the subring enlargement $\tau(L) = \{l + z e_0 \mid l \in
   L,\ p z e_0 \in L\}$, and the rescaled subgroup $\frac{1}{p}\mathfrak{m}_T$.
2. **Liu's ideal-quotient theorem (`NumberTheory.liuQuotientSubring`,
   `NumberTheory.tauSubring_props`, `NumberTheory.liuQuotientSubring_index`)**: for prime $p$ and
   $L \le \mathbb{Z}^{n+2}$ irreducible at $p$ of index $p^{e + n + 2}$ with $\pi(L)$ full at $p$
   and $p e_0 \notin L$, $\frac{1}{p}\mathfrak{m}_{\tau(L)}$ is a unital subring of index $p^e$.

## Main declarations

* `Subring.projTailRingHom`, `Subring.projTailRingHom_def`, `Subring.projTailRingHom_apply`,
  `Subring.projTailRingHom_surjective`.
* `Subring.tauSubring`, `Subring.tauSubring_def`, `Subring.mem_tauSubring`,
  `Subring.le_tauSubring`, `Subring.map_projTailRingHom_tauSubring`.
* `Subring.invPMultipleSubgroup`, `Subring.invPMultipleSubgroup_def`,
  `Subring.mem_invPMultipleSubgroup`.
* `NumberTheory.liuQuotientSubring`, `NumberTheory.tauSubring_props`,
  `NumberTheory.liuQuotientSubring_index`, `NumberTheory.liuQuotientSubring_toAddSubgroup`,
  `NumberTheory.liuQuotientSubring_eq_iff`.
-/

@[expose] public section

open scoped Matrix

namespace Subring

section LiuProjectionAndTau

/-- Liu's projection `π : (Fin (n + 1) → ℤ) →+* (Fin n → ℤ)` dropping coordinate `0`. -/
def projTailRingHom (n : ℕ) : (Fin (n + 1) → ℤ) →+* (Fin n → ℤ) where
  toFun x i := x i.succ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `Subring.projTailRingHom`. -/
theorem projTailRingHom_def (n : ℕ) :
    projTailRingHom n =
      { toFun := fun x i ↦ x i.succ
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Coordinate evaluation of `Subring.projTailRingHom`. -/
@[simp, grind =]
theorem projTailRingHom_apply (n : ℕ) (x : Fin (n + 1) → ℤ) (i : Fin n) :
    projTailRingHom n x i = x i.succ :=
  rfl

/-- `Subring.projTailRingHom n` is surjective. -/
theorem projTailRingHom_surjective (n : ℕ) : Function.Surjective (projTailRingHom n) :=
  fun y ↦ ⟨Fin.cons 0 y, funext fun i ↦ by simp⟩

/-- Liu's lattice enlargement `τ(L)` of a subring `L : Subring (Fin (n + 1) → ℤ)` at `p`:
elements `l + z • e₀` with `l ∈ L` and `(p * z) • e₀ ∈ L`. -/
def tauSubring {n : ℕ} (p : ℕ) (L : Subring (Fin (n + 1) → ℤ)) : Subring (Fin (n + 1) → ℤ) where
  carrier := {v : Fin (n + 1) → ℤ |
    ∃ l ∈ L, ∃ z : ℤ, ((p : ℤ) * z) • Pi.single 0 (1 : ℤ) ∈ L ∧
      v = l + z • Pi.single 0 (1 : ℤ)}
  zero_mem' := ⟨0, L.zero_mem, 0, by simp, by simp⟩
  one_mem' := ⟨1, L.one_mem, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨l₁, hl₁, z₁, hz₁, rfl⟩ ⟨l₂, hl₂, z₂, hz₂, rfl⟩
    refine ⟨l₁ + l₂, L.add_mem hl₁ hl₂, z₁ + z₂, ?_, by rw [add_smul]; abel⟩
    rw [mul_add, add_smul]; exact L.add_mem hz₁ hz₂
  neg_mem' := by
    rintro _ ⟨l, hl, z, hz, rfl⟩
    refine ⟨-l, L.neg_mem hl, -z, ?_, by rw [neg_smul]; abel⟩
    rw [mul_neg, neg_smul]; exact L.neg_mem hz
  mul_mem' := by
    rintro _ _ ⟨l₁, hl₁, z₁, hz₁, rfl⟩ ⟨l₂, hl₂, z₂, hz₂, rfl⟩
    have hmul_e0 : ∀ (l : Fin (n + 1) → ℤ) (z : ℤ),
        l * (z • Pi.single 0 (1 : ℤ)) = (z * l 0) • Pi.single 0 (1 : ℤ) := fun l z ↦ by
      ext i; induction i using Fin.cases <;> simp [mul_comm]
    have he0_sq : (Pi.single 0 (1 : ℤ) : Fin (n + 1) → ℤ) * Pi.single 0 (1 : ℤ) =
        Pi.single 0 (1 : ℤ) := by ext i; induction i using Fin.cases <;> simp
    refine ⟨l₁ * l₂, L.mul_mem hl₁ hl₂, z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂, ?_, ?_⟩
    · have h1 : ((p : ℤ) * (z₁ * l₂ 0)) • Pi.single 0 (1 : ℤ) =
          l₂ * (((p : ℤ) * z₁) • Pi.single 0 (1 : ℤ)) := by
        rw [hmul_e0 l₂ ((p : ℤ) * z₁)]; congr 1; ring
      have h2 : ((p : ℤ) * (z₂ * l₁ 0)) • Pi.single 0 (1 : ℤ) =
          l₁ * (((p : ℤ) * z₂) • Pi.single 0 (1 : ℤ)) := by
        rw [hmul_e0 l₁ ((p : ℤ) * z₂)]; congr 1; ring
      have h3 : ((p : ℤ) * (z₁ * z₂)) • (Pi.single 0 (1 : ℤ) : Fin (n + 1) → ℤ) =
          z₂ • (((p : ℤ) * z₁) • (Pi.single 0 (1 : ℤ) : Fin (n + 1) → ℤ)) := by
        rw [smul_smul]; congr 1; ring
      rw [mul_add, mul_add, add_smul, add_smul, h1, h2, h3]
      exact L.add_mem (L.add_mem (L.mul_mem hl₂ hz₁) (L.mul_mem hl₁ hz₂)) (L.zsmul_mem hz₁ z₂)
    · calc (l₁ + z₁ • Pi.single 0 (1 : ℤ)) * (l₂ + z₂ • Pi.single 0 (1 : ℤ))
          = l₁ * l₂ + (l₁ * (z₂ • Pi.single 0 (1 : ℤ)) + l₂ * (z₁ • Pi.single 0 (1 : ℤ)) +
              (z₁ * z₂) • (Pi.single 0 (1 : ℤ) * Pi.single 0 (1 : ℤ))) := by
            simp only [add_mul, mul_add, smul_mul_smul_comm, mul_comm l₂ _]; abel
        _ = l₁ * l₂ + (z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂) • Pi.single 0 (1 : ℤ) := by
            rw [hmul_e0 l₁ z₂, hmul_e0 l₂ z₁, he0_sq, add_smul, add_smul]; abel

/-- Definitional unfolding of `Subring.tauSubring`. -/
theorem tauSubring_def {n : ℕ} (p : ℕ) (L : Subring (Fin (n + 1) → ℤ)) :
    (tauSubring p L : Set (Fin (n + 1) → ℤ)) = {v : Fin (n + 1) → ℤ |
      ∃ l ∈ L, ∃ z : ℤ, ((p : ℤ) * z) • Pi.single 0 (1 : ℤ) ∈ L ∧
        v = l + z • Pi.single 0 (1 : ℤ)} :=
  rfl

/-- Membership characterization for `Subring.tauSubring`. -/
@[simp, grind =]
theorem mem_tauSubring {n p : ℕ} {L : Subring (Fin (n + 1) → ℤ)} {v : Fin (n + 1) → ℤ} :
    v ∈ tauSubring p L ↔
      ∃ l ∈ L, ∃ z : ℤ, ((p : ℤ) * z) • Pi.single 0 (1 : ℤ) ∈ L ∧
        v = l + z • Pi.single 0 (1 : ℤ) :=
  Iff.rfl

/-- `L` is contained in `tauSubring p L`. -/
theorem le_tauSubring {n : ℕ} (p : ℕ) (L : Subring (Fin (n + 1) → ℤ)) :
    L ≤ tauSubring p L := fun x hx ↦ ⟨x, hx, 0, by simp, by simp⟩

/-- `tauSubring p L` has the same projection under `projTailRingHom n` as `L`. -/
theorem map_projTailRingHom_tauSubring {n : ℕ} (p : ℕ) (L : Subring (Fin (n + 1) → ℤ)) :
    (tauSubring p L).map (projTailRingHom n) = L.map (projTailRingHom n) := by
  ext y
  simp only [Subring.mem_map, mem_tauSubring]
  constructor
  · rintro ⟨_, ⟨l, hl, z, _, rfl⟩, rfl⟩
    exact ⟨l, hl, funext fun i ↦ by simp⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, le_tauSubring p L hl, rfl⟩

/-- The rescaled subgroup `(1 / p) m_T = {w | (p : ℤ) • w ∈ T}` of a subring `T`. -/
def invPMultipleSubgroup {n : ℕ} (p : ℕ) (T : Subring (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) :=
  (T.pMultipleSubgroup p).comap (zsmulAddGroupHom (p : ℤ))

/-- Definitional unfolding of `Subring.invPMultipleSubgroup`. -/
theorem invPMultipleSubgroup_def {n : ℕ} (p : ℕ) (T : Subring (Fin n → ℤ)) :
    invPMultipleSubgroup p T = (T.pMultipleSubgroup p).comap (zsmulAddGroupHom (p : ℤ)) :=
  rfl

/-- Membership characterization for `Subring.invPMultipleSubgroup`. -/
@[simp, grind =]
theorem mem_invPMultipleSubgroup {n p : ℕ} {T : Subring (Fin n → ℤ)} {w : Fin n → ℤ} :
    w ∈ invPMultipleSubgroup p T ↔ (p : ℤ) • w ∈ T := by
  rw [invPMultipleSubgroup, AddSubgroup.mem_comap, zsmulAddGroupHom_apply, mem_pMultipleSubgroup]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ dvd_mul_right _ _⟩⟩

end LiuProjectionAndTau

end Subring

namespace NumberTheory

section LiuQuotient

open Subring

private lemma pIdeal_sq_le_span_of_isFullAt {k p : ℕ} (hp : 0 < p)
    {L' : Subring (Fin (k + 1) → ℤ)} (hL'_fin : L'.toAddSubgroup.FiniteIndex)
    (hfull : L'.IsFullAt p) :
    L'.pIdeal p ^ 2 ≤ Ideal.span {(p : L')} := by
  let m' := L'.pIdeal p
  let pL' := Submodule.comap m'.subtype (Ideal.span {(p : L')})
  let ψ : L'.toAddSubgroup →+ ZMod p :=
    { toFun := fun x ↦ (x.1 0 : ZMod p)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hψ_surj : Function.Surjective ψ := fun a ↦ by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨⟨m • 1, L'.zsmul_mem L'.one_mem m⟩, by simp [ψ]⟩
  have hψ_ker : ψ.ker = (L'.pMultipleSubgroup p).addSubgroupOf L'.toAddSubgroup := by
    ext ⟨x, hx⟩
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_pMultipleSubgroup]
    refine ⟨fun h0 ↦ ⟨hx, fun i ↦ ?_⟩, fun ⟨_, hdvd⟩ ↦ ?_⟩
    · have hirr' : (x i : ZMod p) = (x 0 : ZMod p) := hfull.1 x hx i 0
      have hx0 : ((x 0 : ℤ) : ZMod p) = 0 := h0
      rw [hx0] at hirr'
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hirr'
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd 0)
  have hm'_idx : (L'.pMultipleSubgroup p).relIndex L'.toAddSubgroup = p := by
    change Nat.card (L'.toAddSubgroup ⧸ (L'.pMultipleSubgroup p).addSubgroupOf L'.toAddSubgroup) = p
    rw [← hψ_ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      Nat.card_zmod]
  have hpL'_idx := pSMul_relIndex_in_subring hp L' hL'_fin
  have hle_p : L'.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ)) ≤ L'.pMultipleSubgroup p :=
    fun _ ⟨x, hx, h⟩ ↦
      h ▸ mem_pMultipleSubgroup.mpr ⟨L'.zsmul_mem hx (p : ℤ), fun _ ↦ dvd_mul_right _ _⟩
  have htower := AddSubgroup.relIndex_mul_relIndex _ (L'.pMultipleSubgroup p) L'.toAddSubgroup
    hle_p (pMultipleSubgroup_le p L')
  rw [hm'_idx, hpL'_idx, pow_succ', mul_comm] at htower
  have hcard_div : (L'.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))).relIndex
      (L'.pMultipleSubgroup p) = p ^ k := mul_left_cancel₀ hp.ne' htower
  let eQ : (m' ⧸ pL') ≃+
      (L'.pMultipleSubgroup p ⧸
        (L'.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))).addSubgroupOf (L'.pMultipleSubgroup p)) :=
    { toFun := QuotientAddGroup.map _ _
        { toFun := fun x ↦ ⟨x.1.1, mem_pMultipleSubgroup.mpr ⟨x.1.2, mem_pIdeal.mp x.2⟩⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl } fun x hx ↦ by
            rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map]
            obtain ⟨⟨c, hc⟩, hmul⟩ := Ideal.mem_span_singleton.mp hx
            refine ⟨c, hc, funext fun i ↦ ?_⟩
            have hi := congrFun (congrArg (fun u : L' ↦ (u : Fin (k + 1) → ℤ)) hmul) i
            have hpL : ((p : L') : Fin (k + 1) → ℤ) i = (p : ℤ) := rfl
            simp only [Subring.coe_mul, Pi.mul_apply, hpL] at hi
            change (x.1 : Fin (k + 1) → ℤ) i = (p : ℤ) * c i at hi
            exact hi.symm
      invFun := QuotientAddGroup.map _ _
        { toFun := fun x ↦ ⟨⟨x.1, (mem_pMultipleSubgroup.mp x.2).1⟩,
            mem_pIdeal.mpr (mem_pMultipleSubgroup.mp x.2).2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl } fun x hx ↦ by
            rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map] at hx
            obtain ⟨c, hc, hcx⟩ := hx
            rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
              Ideal.mem_span_singleton]
            refine ⟨⟨c, hc⟩, Subtype.ext (funext fun i ↦ ?_)⟩
            have hi := congrFun hcx i
            have hpL : ((p : L') : Fin (k + 1) → ℤ) i = (p : ℤ) := rfl
            simp only [zsmulAddGroupHom_apply, Pi.smul_apply, smul_eq_mul] at hi
            simp only [Subring.coe_mul, Pi.mul_apply, hpL]
            change (x.1 : Fin (k + 1) → ℤ) i = (p : ℤ) * c i
            exact hi.symm
      left_inv := fun q ↦ by induction q using Submodule.Quotient.induction_on with | _ x => rfl
      right_inv := fun q ↦ by induction q using QuotientAddGroup.induction_on with | H x => rfl
      map_add' := fun _ _ ↦ map_add _ _ _ }
  have hpL'_card : Nat.card (m' ⧸ pL') = p ^ k := (Nat.card_congr eQ.toEquiv).trans hcard_div
  have hfin_q : Finite (m' ⧸ pL') :=
    Nat.finite_of_card_ne_zero (hpL'_card ▸ pow_ne_zero _ hp.ne')
  let q_surj : (m' ⧸ pL') →ₗ[↥L']
      (m' ⧸ Submodule.comap m'.subtype (m' ^ 2 + Ideal.span {(p : L')})) :=
    Submodule.factor (Submodule.comap_mono le_sup_right)
  have hcard_eq : Nat.card (m' ⧸ pL') =
      Nat.card (m' ⧸ Submodule.comap m'.subtype (m' ^ 2 + Ideal.span {(p : L')})) := by
    rw [hpL'_card, hfull.2, Nat.add_sub_cancel]
  have hq_bij : Function.Bijective q_surj :=
    (Nat.bijective_iff_surjective_and_card q_surj).mpr ⟨Submodule.factor_surjective _, hcard_eq⟩
  intro x hx
  have h0 : q_surj (Submodule.Quotient.mk ⟨x, Ideal.pow_le_self two_ne_zero hx⟩) = 0 := by
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact Ideal.mem_sup_left hx
  have h0' := hq_bij.1 (h0.trans (map_zero q_surj).symm)
  rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0'

private lemma dvd_A00_sq_of_notMem {p n e : ℕ} (hp : p.Prime) {L : Subring (Fin (n + 2) → ℤ)}
    (hidx : L.toAddSubgroup.index = p ^ (e + (n + 2))) (hIrr : L.IsIrreducible p)
    (hnot : (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L) :
    let hLfin : L.toAddSubgroup.FiniteIndex :=
      AddSubgroup.finiteIndex_iff.mpr (hidx.symm ▸ (pow_pos hp.pos _).ne')
    let A := L.toAddSubgroup.hermiteNormalForm hLfin
    (p : ℤ) ^ 2 ∣ A 0 0 := by
  intro hLfin A
  have hA_irr : A.IsIrreducibleSubringMatrix p :=
    (L.isIrreducible_iff_hermiteNormalForm hp hLfin).mp hIrr
  have hA_lat : Matrix.intLatticeSubgroup A = L.toAddSubgroup :=
    L.toAddSubgroup.intLatticeSubgroup_hermiteNormalForm hLfin
  have hA00_dvd : A 0 0 ∣ (p : ℤ) ^ (e + (n + 2)) := by
    have hdet : A.det = (p : ℤ) ^ (e + (n + 2)) := by
      rw [AddSubgroup.det_hermiteNormalForm_eq_index, hidx, Nat.cast_pow]
    rw [← hdet, hA_irr.isColHermiteNormalForm.det_eq_prod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)
  have h1_lt : 1 < A 0 0 := hA_irr.one_lt_diag (by simp)
  have hnat_dvd : (A 0 0).natAbs ∣ p ^ (e + (n + 2)) := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_of_nonneg (by omega), Nat.cast_pow]
    exact hA00_dvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hnat_dvd
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk; omega
  have hk_ne1 : k ≠ 1 := fun h1 ↦ by
    rw [h1, pow_one] at hk
    apply hnot
    have hcol0 : (p : ℤ) • Pi.single 0 (1 : ℤ) = A.col 0 := by
      ext r; induction r using Fin.cases with
      | zero =>
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Matrix.col_apply]
        exact (by rw [← Int.natAbs_of_nonneg (by omega : 0 ≤ A 0 0), hk] :
          A 0 0 = p).symm
      | succ r' =>
        simp only [Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero r'), smul_eq_mul,
          mul_zero, Matrix.col_apply]
        exact (hA_irr.isColHermiteNormalForm.eq_zero_of_lt (Fin.succ_pos r')).symm
    rw [← Subring.mem_toAddSubgroup, ← hA_lat, hcol0]
    exact Matrix.col_mem_intLatticeSubgroup A 0
  have hA00_eq : A 0 0 = (p : ℤ) ^ k := by
    rw [← Int.natAbs_of_nonneg (by omega : 0 ≤ A 0 0), hk, Nat.cast_pow]
  exact hA00_eq ▸ pow_dvd_pow (p : ℤ) (by omega : 2 ≤ k)

/-- For prime `p`, `L : Subring (Fin (n + 2) → ℤ)` irreducible at `p` of index `p ^ (e + n + 2)`
with `(L.map (projTailRingHom (n + 1))).IsFullAt p` and `(p : ℤ) • Pi.single 0 1 ∉ L`,
`invPMultipleSubgroup p (tauSubring p L)` is a unital subring of index `p ^ e`. -/
def liuQuotientSubring {p n e : ℕ} (hp : p.Prime) {L : Subring (Fin (n + 2) → ℤ)}
    (hidx : L.toAddSubgroup.index = p ^ (e + (n + 2))) (hIrr : L.IsIrreducible p)
    (hfull : (L.map (projTailRingHom (n + 1))).IsFullAt p)
    (hnot : (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L) : Subring (Fin (n + 2) → ℤ) where
  toAddSubgroup := invPMultipleSubgroup p (tauSubring p L)
  one_mem' := by
    rw [AddSubgroup.mem_carrier, mem_invPMultipleSubgroup]
    exact le_tauSubring p L (L.zsmul_mem L.one_mem (p : ℤ))
  mul_mem' := by
    intro w₁ w₂ hw₁ hw₂
    rw [AddSubgroup.mem_carrier, mem_invPMultipleSubgroup] at hw₁ hw₂ ⊢
    have hLfin : L.toAddSubgroup.FiniteIndex :=
      AddSubgroup.finiteIndex_iff.mpr (hidx.symm ▸ (pow_pos hp.pos _).ne')
    let A := L.toAddSubgroup.hermiteNormalForm hLfin
    have hA_irr : A.IsIrreducibleSubringMatrix p :=
      (L.isIrreducible_iff_hermiteNormalForm hp hLfin).mp hIrr
    have hA_lat : Matrix.intLatticeSubgroup A = L.toAddSubgroup :=
      L.toAddSubgroup.intLatticeSubgroup_hermiteNormalForm hLfin
    have hp2_dvd_A00 : (p : ℤ) ^ 2 ∣ A 0 0 := dvd_A00_sq_of_notMem hp hidx hIrr hnot
    have hz_dvd : ∀ z : ℤ, ((p : ℤ) * z) • Pi.single 0 (1 : ℤ) ∈ L → (p : ℤ) ∣ z := by
      intro z hz
      have hmem : ((p : ℤ) * z) • Pi.single 0 (1 : ℤ) ∈ Matrix.intLatticeSubgroup A := by
        rwa [hA_lat]
      have hzero : ∀ r : Fin (n + 2), 0 < r →
          (((p : ℤ) * z) • (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ)) r = 0 :=
        fun r hr ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hr.ne', smul_zero]
      have hdvd :=
        (hA_irr.isColHermiteNormalForm.isUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero
          (fun i ↦ (hA_irr.isColHermiteNormalForm.diag_pos i).ne') hzero).mp hmem
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hdvd
      have hdvd2 := dvd_trans hp2_dvd_A00 hdvd
      rw [sq] at hdvd2
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hdvd2
    rcases mem_tauSubring.mp hw₁ with ⟨l₁, hl₁, z₁, hz₁, hx₁⟩
    rcases mem_tauSubring.mp hw₂ with ⟨l₂, hl₂, z₂, hz₂, hx₂⟩
    have hpz₁ : (p : ℤ) ∣ z₁ := hz_dvd z₁ hz₁
    have hpz₂ : (p : ℤ) ∣ z₂ := hz_dvd z₂ hz₂
    have hL₁ : l₁ ∈ L.pMultipleSubgroup p := by
      refine mem_pMultipleSubgroup.mpr ⟨hl₁, fun i ↦ ?_⟩
      have hpi : (p : ℤ) ∣ ((p : ℤ) • w₁) i := dvd_mul_right _ _
      rw [hx₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpi
      have he0 : (p : ℤ) ∣ z₁ * (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) i := by
        induction i using Fin.cases <;> simp [hpz₁]
      exact (dvd_add_left he0).mp hpi
    have hL₂ : l₂ ∈ L.pMultipleSubgroup p := by
      refine mem_pMultipleSubgroup.mpr ⟨hl₂, fun i ↦ ?_⟩
      have hpi : (p : ℤ) ∣ ((p : ℤ) • w₂) i := dvd_mul_right _ _
      rw [hx₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpi
      have he0 : (p : ℤ) ∣ z₂ * (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) i := by
        induction i using Fin.cases <;> simp [hpz₂]
      exact (dvd_add_left he0).mp hpi
    let π := projTailRingHom (n + 1)
    let L' := L.map π
    have hL'_fin : L'.toAddSubgroup.FiniteIndex := by
      rw [AddSubgroup.finiteIndex_iff]
      have hdvd : L'.toAddSubgroup.index ∣ L.toAddSubgroup.index :=
        AddSubgroup.index_map_dvd (H := L.toAddSubgroup) (f := π.toAddMonoidHom)
          (projTailRingHom_surjective (n + 1))
      intro h0
      rw [h0, zero_dvd_iff, hidx] at hdvd
      exact (pow_ne_zero _ hp.ne_zero) hdvd
    have hπ_sq_le := pIdeal_sq_le_span_of_isFullAt hp.pos hL'_fin hfull
    have hprod' :
        (⟨π (l₁ * l₂), L'.mul_mem ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩⟩ : L') ∈ L'.pIdeal p ^ 2 := by
      rw [pow_two, show (⟨π (l₁ * l₂), L'.mul_mem ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩⟩ : L') =
          ⟨π l₁, ⟨l₁, hl₁, rfl⟩⟩ * ⟨π l₂, ⟨l₂, hl₂, rfl⟩⟩ from Subtype.ext (map_mul π l₁ l₂)]
      exact Ideal.mul_mem_mul (r := (⟨π l₁, ⟨l₁, hl₁, rfl⟩⟩ : L'))
        (s := (⟨π l₂, ⟨l₂, hl₂, rfl⟩⟩ : L'))
        (mem_pIdeal.mpr fun (i : Fin (n + 1)) ↦ (mem_pMultipleSubgroup.mp hL₁).2 i.succ)
        (mem_pIdeal.mpr fun (i : Fin (n + 1)) ↦ (mem_pMultipleSubgroup.mp hL₂).2 i.succ)
    obtain ⟨⟨_, ⟨z, hz, rfl⟩⟩, hmul'⟩ := Ideal.mem_span_singleton.mp (hπ_sq_le hprod')
    have hz_dvd_tail : ∀ i : Fin (n + 1), (p : ℤ) ∣ z i.succ := fun i ↦ by
      have hi := congrFun (congrArg (fun u : L' ↦ (u : Fin (n + 1) → ℤ)) hmul') i
      change l₁ i.succ * l₂ i.succ = (p : ℤ) * z i.succ at hi
      have hsq : (p : ℤ) ^ 2 ∣ l₁ i.succ * l₂ i.succ := by
        rw [sq]
        exact mul_dvd_mul ((mem_pMultipleSubgroup.mp hL₁).2 i.succ)
          ((mem_pMultipleSubgroup.mp hL₂).2 i.succ)
      rw [hi, sq] at hsq
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hsq
    have hz_mem : z ∈ L.pMultipleSubgroup p := by
      refine mem_pMultipleSubgroup.mpr ⟨hz, fun i ↦ ?_⟩
      induction i using Fin.cases with
      | zero =>
        have h01 : (z 0 : ZMod p) = (z (0 : Fin (n + 1)).succ : ZMod p) := hIrr z hz 0 _
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hz_dvd_tail 0)] at h01
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h01
      | succ i' => exact hz_dvd_tail i'
    have hdiff_tail : ∀ r : Fin (n + 2), 0 < r → (l₁ * l₂ - (p : ℤ) • z) r = 0 := by
      intro r hr
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hr.ne'
      have hi := congrFun (congrArg (fun u : L' ↦ (u : Fin (n + 1) → ℤ)) hmul') i
      change l₁ i.succ * l₂ i.succ = (p : ℤ) * z i.succ at hi
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hi, sub_self]
    have hdiff_L : l₁ * l₂ - (p : ℤ) • z ∈ L :=
      L.sub_mem (L.mul_mem hl₁ hl₂) (L.zsmul_mem hz (p : ℤ))
    have hdiff_A : l₁ * l₂ - (p : ℤ) • z ∈ Matrix.intLatticeSubgroup A := by rwa [hA_lat]
    obtain ⟨q, hq⟩ :=
      (hA_irr.isColHermiteNormalForm.isUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero
        (fun i ↦ (hA_irr.isColHermiteNormalForm.diag_pos i).ne') hdiff_tail).mp hdiff_A
    have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    let d₀ := (l₁ * l₂ - (p : ℤ) • z) 0
    have hd₀_dvd : (p : ℤ) ∣ d₀ :=
      dvd_trans (dvd_trans (dvd_pow_self _ two_ne_zero) hp2_dvd_A00) ⟨q, hq⟩
    have hd₀_e0 : d₀ • Pi.single 0 (1 : ℤ) = l₁ * l₂ - (p : ℤ) • z := by
      ext r; induction r using Fin.cases with
      | zero => simp [d₀]
      | succ r' =>
        simp only [Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero r'), smul_eq_mul, mul_zero]
        exact (hdiff_tail r'.succ (Fin.succ_pos r')).symm
    let d₀' := d₀ / (p : ℤ)
    let z₁' := z₁ / (p : ℤ)
    let z₂' := z₂ / (p : ℤ)
    let l₁' := l₁ 0 / (p : ℤ)
    let l₂' := l₂ 0 / (p : ℤ)
    have hpd₀ : (p : ℤ) * d₀' = d₀ := Int.mul_ediv_cancel' hd₀_dvd
    have hpz₁' : (p : ℤ) * z₁' = z₁ := Int.mul_ediv_cancel' hpz₁
    have hpz₂' : (p : ℤ) * z₂' = z₂ := Int.mul_ediv_cancel' hpz₂
    have hpl₁' : (p : ℤ) * l₁' = l₁ 0 := Int.mul_ediv_cancel' ((mem_pMultipleSubgroup.mp hL₁).2 0)
    have hpl₂' : (p : ℤ) * l₂' = l₂ 0 := Int.mul_ediv_cancel' ((mem_pMultipleSubgroup.mp hL₂).2 0)
    let c₀ : ℤ := d₀' + z₁ * l₂' + z₂ * l₁' + (p : ℤ) * z₁' * z₂'
    have hmul_e0 : ∀ (l : Fin (n + 2) → ℤ) (z : ℤ),
        l * (z • Pi.single 0 (1 : ℤ)) = (z * l 0) • Pi.single 0 (1 : ℤ) := fun l z ↦ by
      ext i; induction i using Fin.cases <;> simp [mul_comm]
    have he0_sq : (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) * Pi.single 0 (1 : ℤ) =
        Pi.single 0 (1 : ℤ) := by ext i; induction i using Fin.cases <;> simp
    have hprod_eq : ((p : ℤ) • w₁) * ((p : ℤ) • w₂) =
        (p : ℤ) • (z + c₀ • Pi.single 0 (1 : ℤ)) := by
      have hLHS : ((p : ℤ) • w₁) * ((p : ℤ) • w₂) =
          l₁ * l₂ + (z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂) • Pi.single 0 (1 : ℤ) := by
        rw [hx₁, hx₂]
        calc (l₁ + z₁ • Pi.single 0 (1 : ℤ)) * (l₂ + z₂ • Pi.single 0 (1 : ℤ))
            = l₁ * l₂ + (l₁ * (z₂ • Pi.single 0 (1 : ℤ)) + l₂ * (z₁ • Pi.single 0 (1 : ℤ)) +
                (z₁ * z₂) • (Pi.single 0 (1 : ℤ) * Pi.single 0 (1 : ℤ))) := by
              simp only [add_mul, mul_add, smul_mul_smul_comm, mul_comm l₂ _]; abel
          _ = l₁ * l₂ + (z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂) • Pi.single 0 (1 : ℤ) := by
              rw [hmul_e0 l₁ z₂, hmul_e0 l₂ z₁, he0_sq, add_smul, add_smul]; abel
      rw [hLHS]
      ext i
      have h0_i : (l₁ * l₂) i =
          (p : ℤ) * z i + d₀ * (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) i := by
        have := congrFun hd₀_e0 i
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
        linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h0_i]
      have hpc₀ : (p : ℤ) * c₀ = d₀ + (z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂) := by
        dsimp only [c₀]
        calc (p : ℤ) * (d₀' + z₁ * l₂' + z₂ * l₁' + (p : ℤ) * z₁' * z₂')
            = (p : ℤ) * d₀' + z₁ * ((p : ℤ) * l₂') + z₂ * ((p : ℤ) * l₁') +
                ((p : ℤ) * z₁') * ((p : ℤ) * z₂') := by ring
          _ = d₀ + (z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂) := by
            rw [hpd₀, hpl₂', hpl₁', hpz₁', hpz₂']; ring
      let e0i : ℤ := (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) i
      change (p : ℤ) * z i + d₀ * e0i + (z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂) * e0i =
        (p : ℤ) * (z i + c₀ * e0i)
      calc (p : ℤ) * z i + d₀ * e0i + (z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂) * e0i
          = (p : ℤ) * z i + (d₀ + (z₁ * l₂ 0 + z₂ * l₁ 0 + z₁ * z₂)) * e0i := by ring
        _ = (p : ℤ) * (z i + c₀ * e0i) := by rw [← hpc₀]; ring
    have hmul_tau : (p : ℤ) • ((p : ℤ) • (w₁ * w₂)) =
        (p : ℤ) • (z + c₀ • Pi.single 0 (1 : ℤ)) := by
      rw [← hprod_eq]; ext i; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
    have hmem_tau : (p : ℤ) • (w₁ * w₂) = z + c₀ • Pi.single 0 (1 : ℤ) :=
      funext fun i ↦ mul_left_cancel₀ hpZ (by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul_tau i)
    rw [hmem_tau]
    refine ⟨z, hz, c₀, ?_, rfl⟩
    have hpc₀_L : ((p : ℤ) * c₀) • Pi.single 0 (1 : ℤ) =
        (l₁ * l₂ - (p : ℤ) • z) + l₂' • (((p : ℤ) * z₁) • Pi.single 0 (1 : ℤ)) +
          l₁' • (((p : ℤ) * z₂) • Pi.single 0 (1 : ℤ)) +
          z₂' • (((p : ℤ) * z₁) • Pi.single 0 (1 : ℤ)) := by
      rw [← hd₀_e0, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul, ← add_smul]
      congr 1
      dsimp only [c₀]
      calc (p : ℤ) * (d₀' + z₁ * l₂' + z₂ * l₁' + (p : ℤ) * z₁' * z₂')
          = (p : ℤ) * d₀' + l₂' * ((p : ℤ) * z₁) + l₁' * ((p : ℤ) * z₂) +
              z₂' * ((p : ℤ) * ((p : ℤ) * z₁')) := by ring
        _ = d₀ + l₂' * ((p : ℤ) * z₁) + l₁' * ((p : ℤ) * z₂) +
              z₂' * ((p : ℤ) * z₁) := by rw [hpd₀, hpz₁']
    rw [hpc₀_L]
    exact L.add_mem (L.add_mem (L.add_mem hdiff_L (L.zsmul_mem hz₁ l₂')) (L.zsmul_mem hz₂ l₁'))
      (L.zsmul_mem hz₁ z₂')

/-- Key index and irreducibility properties of `tauSubring p L` under Liu's ideal-quotient
hypotheses. -/
theorem tauSubring_props {p n e : ℕ} (hp : p.Prime) {L : Subring (Fin (n + 2) → ℤ)}
    (hidx : L.toAddSubgroup.index = p ^ (e + (n + 2))) (hIrr : L.IsIrreducible p)
    (hnot : (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L) :
    L.toAddSubgroup.relIndex (tauSubring p L).toAddSubgroup = p ∧
      (tauSubring p L).toAddSubgroup.index = p ^ (e + (n + 1)) ∧
      (tauSubring p L).IsIrreducible p ∧
      ((tauSubring p L).pMultipleSubgroup p).relIndex (tauSubring p L).toAddSubgroup = p ∧
      ((tauSubring p L).pMultipleSubgroup p).index = p ^ (e + (n + 2)) := by
  have hLfin : L.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr (hidx.symm ▸ (pow_pos hp.pos _).ne')
  let A := L.toAddSubgroup.hermiteNormalForm hLfin
  have hA_irr : A.IsIrreducibleSubringMatrix p :=
    (L.isIrreducible_iff_hermiteNormalForm hp hLfin).mp hIrr
  have hA_lat : Matrix.intLatticeSubgroup A = L.toAddSubgroup :=
    L.toAddSubgroup.intLatticeSubgroup_hermiteNormalForm hLfin
  let d : ℤ := A 0 0 / (p : ℤ)
  have hpd : (p : ℤ) * d = A 0 0 := Int.mul_ediv_cancel' (hA_irr.diag_dvd (by simp))
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hd_pos : 0 < d := by
    have := hA_irr.isColHermiteNormalForm.diag_pos 0
    have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
    nlinarith
  have hd_mem_L : ∀ z : ℤ, ((p : ℤ) * z) • Pi.single 0 (1 : ℤ) ∈ L ↔ d ∣ z := by
    intro z
    have hzero : ∀ r : Fin (n + 2), 0 < r →
        (((p : ℤ) * z) • (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ)) r = 0 :=
      fun r hr ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hr.ne', smul_zero]
    rw [← Subring.mem_toAddSubgroup, ← hA_lat,
      hA_irr.isColHermiteNormalForm.isUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero
        (fun i ↦ (hA_irr.isColHermiteNormalForm.diag_pos i).ne') hzero]
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← hpd]
    exact mul_dvd_mul_iff_left hpZ
  have htau_rel : L.toAddSubgroup.relIndex (tauSubring p L).toAddSubgroup = p := by
    let ψ : ℤ →+ (tauSubring p L).toAddSubgroup ⧸ L.toAddSubgroup.addSubgroupOf
        (tauSubring p L).toAddSubgroup :=
      { toFun := fun k ↦ QuotientAddGroup.mk ⟨(k * d) • Pi.single 0 (1 : ℤ),
          mem_tauSubring.mpr ⟨0, L.zero_mem, k * d,
            (hd_mem_L (k * d)).mpr (dvd_mul_left _ _), by simp⟩⟩
        map_zero' := by
          simp [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
        map_add' := fun a b ↦ by
          rw [← QuotientAddGroup.mk_add]; congr 1; ext i; simp [add_mul] }
    have hψ_surj : Function.Surjective ψ := fun q ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        rcases mem_tauSubring.mp x.2 with ⟨l, hl, z, hz, hxl⟩
        obtain ⟨k, rfl⟩ := (hd_mem_L z).mp hz
        refine ⟨k, ?_⟩
        symm
        change QuotientAddGroup.mk x = QuotientAddGroup.mk ⟨(k * d) • Pi.single 0 (1 : ℤ), _⟩
        rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
        have hdiff : -x.1 + (k * d) • Pi.single 0 (1 : ℤ) = -l := by rw [hxl, mul_comm d k]; abel
        change -x.1 + (k * d) • Pi.single 0 (1 : ℤ) ∈ L
        rw [hdiff]; exact L.neg_mem hl
    have hψ_ker : ψ.ker = AddSubgroup.zmultiples (p : ℤ) := by
      ext k
      rw [AddMonoidHom.mem_ker]
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, Int.mem_zmultiples_iff]
      change (k * d) • Pi.single 0 (1 : ℤ) ∈ L ↔ (p : ℤ) ∣ k
      have hzero : ∀ r : Fin (n + 2), 0 < r →
          ((k * d) • (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ)) r = 0 :=
        fun r hr ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hr.ne', smul_zero]
      rw [← Subring.mem_toAddSubgroup, ← hA_lat,
        hA_irr.isColHermiteNormalForm.isUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero
          (fun i ↦ (hA_irr.isColHermiteNormalForm.diag_pos i).ne') hzero]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← hpd]
      rw [mul_comm (p : ℤ) d, mul_comm k d]
      exact mul_dvd_mul_iff_left hd_pos.ne'
    change Nat.card ((tauSubring p L).toAddSubgroup ⧸
      L.toAddSubgroup.addSubgroupOf (tauSubring p L).toAddSubgroup) = p
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).symm.toEquiv,
      hψ_ker, ← AddSubgroup.index_eq_card, Int.index_zmultiples, Int.natAbs_natCast]
  have htau_idx : (tauSubring p L).toAddSubgroup.index = p ^ (e + (n + 1)) := by
    have h := AddSubgroup.relIndex_mul_index
      (H := L.toAddSubgroup) (K := (tauSubring p L).toAddSubgroup) (le_tauSubring p L)
    rw [htau_rel, hidx, show e + (n + 2) = (e + (n + 1)) + 1 by omega, pow_succ'] at h
    exact mul_left_cancel₀ hp.ne_zero h
  have hp_dvd_d : (p : ℤ) ∣ d := by
    have hp2 : (p : ℤ) ^ 2 ∣ A 0 0 := dvd_A00_sq_of_notMem hp hidx hIrr hnot
    rw [← hpd, sq] at hp2
    exact (mul_dvd_mul_iff_left hpZ).mp hp2
  have htau_irr : (tauSubring p L).IsIrreducible p := by
    rw [Subring.isIrreducible_iff]
    rintro _ ⟨l, hl, z, hz, rfl⟩ i j
    obtain ⟨k, rfl⟩ := (hd_mem_L z).mp hz
    have hzk : ((d * k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_of_dvd_left hp_dvd_d k)
    have hlij : (l i : ZMod p) = (l j : ZMod p) := hIrr l hl i j
    have he0 : ∀ r : Fin (n + 2),
        (((d * k) • Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) r : ZMod p) = 0 :=
      fun r ↦ by
        induction r using Fin.cases with
        | zero => simp [hzk]
        | succ r' => simp
    simp only [Pi.add_apply]
    push_cast
    rw [hlij, he0 i, he0 j]
  let m_tau := (tauSubring p L).pMultipleSubgroup p
  have hm_tau_idx : m_tau.relIndex (tauSubring p L).toAddSubgroup = p := by
    let φ : (tauSubring p L).toAddSubgroup →+ ZMod p :=
      { toFun := fun x ↦ (x.1 0 : ZMod p)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
    have hφ_surj : Function.Surjective φ := fun a ↦ by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      exact ⟨⟨k • 1, (tauSubring p L).zsmul_mem (tauSubring p L).one_mem k⟩, by simp [φ]⟩
    have hφ_ker : φ.ker = m_tau.addSubgroupOf (tauSubring p L).toAddSubgroup := by
      ext ⟨x, hx⟩
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_pMultipleSubgroup]
      refine ⟨fun h0 ↦ ⟨hx, fun i ↦ ?_⟩, fun ⟨_, hdvd⟩ ↦ ?_⟩
      · have hirr := htau_irr x hx i 0
        have hx0 : ((x 0 : ℤ) : ZMod p) = 0 := h0
        rw [hx0] at hirr
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hirr
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd 0)
    change Nat.card ((tauSubring p L).toAddSubgroup ⧸
      m_tau.addSubgroupOf (tauSubring p L).toAddSubgroup) = p
    rw [← hφ_ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
      Nat.card_zmod]
  have hm_tau_total : m_tau.index = p ^ (e + (n + 2)) := by
    have h := AddSubgroup.relIndex_mul_index (pMultipleSubgroup_le p (tauSubring p L))
    rw [hm_tau_idx, htau_idx] at h
    rw [← h, show e + (n + 2) = (e + (n + 1)) + 1 by omega, pow_succ']
  exact ⟨htau_rel, htau_idx, htau_irr, hm_tau_idx, hm_tau_total⟩

/-- `liuQuotientSubring` has index `p ^ e` in `Fin (n + 2) → ℤ`. -/
theorem liuQuotientSubring_index {p n e : ℕ} (hp : p.Prime) {L : Subring (Fin (n + 2) → ℤ)}
    (hidx : L.toAddSubgroup.index = p ^ (e + (n + 2))) (hIrr : L.IsIrreducible p)
    (hfull : (L.map (projTailRingHom (n + 1))).IsFullAt p)
    (hnot : (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L) :
    (liuQuotientSubring hp hidx hIrr hfull hnot).toAddSubgroup.index = p ^ e := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have ⟨_, _, _, _, hm_tau_total⟩ := tauSubring_props hp hidx hIrr hnot
  let m_tau := (tauSubring p L).pMultipleSubgroup p
  let S' := liuQuotientSubring hp hidx hIrr hfull hnot
  let fMul : (Fin (n + 2) → ℤ) →+ (Fin (n + 2) → ℤ) := zsmulAddGroupHom (p : ℤ)
  have hf_inj : Function.Injective fMul := fun x y hxy ↦ funext fun i ↦
    mul_left_cancel₀ hpZ (by simpa [fMul] using congrFun hxy i)
  have hS'_map : S'.toAddSubgroup.map fMul = m_tau := by
    ext x
    simp only [AddSubgroup.mem_map, S', liuQuotientSubring, fMul,
      zsmulAddGroupHom_apply, m_tau, mem_pMultipleSubgroup]
    change (∃ w, w ∈ invPMultipleSubgroup p (tauSubring p L) ∧ (p : ℤ) • w = x) ↔ _
    simp only [mem_invPMultipleSubgroup]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨hw, fun i ↦ dvd_mul_right _ _⟩
    · rintro ⟨hx, hdvd⟩
      have hx_eq : (p : ℤ) • (fun i ↦ x i / (p : ℤ)) = x :=
        funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
      refine ⟨fun i ↦ x i / (p : ℤ), ?_, hx_eq⟩
      rw [hx_eq]; exact hx
  have hf_range_idx : fMul.range.index = p ^ (n + 2) := by
    have hr : fMul.range = (modRingHom (n + 2) p).toAddMonoidHom.ker := by
      ext x
      rw [AddMonoidHom.mem_range, mem_ker_modRingHom_iff]
      refine ⟨fun ⟨y, hy⟩ i ↦ ?_, fun hx ↦ ⟨fun i ↦ x i / (p : ℤ),
        funext fun i ↦ Int.mul_ediv_cancel' (hx i)⟩⟩
      rw [← hy]; exact dvd_mul_right _ _
    rw [hr, index_ker_modRingHom (n + 2) hp.pos]
  have hmap_idx := S'.toAddSubgroup.index_map_of_injective hf_inj
  rw [hS'_map, hm_tau_total, hf_range_idx, pow_add] at hmap_idx
  exact mul_right_cancel₀ (pow_ne_zero (n + 2) hp.ne_zero) hmap_idx.symm

/-- Underlying additive subgroup of `liuQuotientSubring`. -/
@[simp, grind =]
theorem liuQuotientSubring_toAddSubgroup {p n e : ℕ} (hp : p.Prime) {L : Subring (Fin (n + 2) → ℤ)}
    (hidx : L.toAddSubgroup.index = p ^ (e + (n + 2))) (hIrr : L.IsIrreducible p)
    (hfull : (L.map (projTailRingHom (n + 1))).IsFullAt p)
    (hnot : (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L) :
    (liuQuotientSubring hp hidx hIrr hfull hnot).toAddSubgroup =
      invPMultipleSubgroup p (tauSubring p L) :=
  rfl

/-- Equality criterion for `liuQuotientSubring`. -/
theorem liuQuotientSubring_eq_iff {p n e : ℕ} (hp : p.Prime) {L S : Subring (Fin (n + 2) → ℤ)}
    (hidx : L.toAddSubgroup.index = p ^ (e + (n + 2))) (hIrr : L.IsIrreducible p)
    (hfull : (L.map (projTailRingHom (n + 1))).IsFullAt p)
    (hnot : (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L) :
    liuQuotientSubring hp hidx hIrr hfull hnot = S ↔
      invPMultipleSubgroup p (tauSubring p L) = S.toAddSubgroup :=
  ⟨congrArg Subring.toAddSubgroup, fun h ↦ Subring.ext fun x ↦ SetLike.ext_iff.mp h x⟩

end LiuQuotient

end NumberTheory
