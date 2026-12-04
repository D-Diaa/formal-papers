module

public import PaperLib.GroupTheory.Finite.Crown.Basic
public import PaperLib.GroupTheory.Finite.GeneratingGraph
public import PaperLib.LinearAlgebra.Matrix.BlockCompletion.Nonsingular

import PaperLib.GroupTheory.Finite.Fitting

/-!
# Linear Semidirect Products, First Cohomology Vanishing, and Generating Chains

Diagonal semidirect products $V^u \rtimes K$ for finite faithful irreducible solvable linear
groups $K$ acting on $V$, row-action matrices over the Schur–Wedderburn endomorphism field
$F = \mathrm{End}_K(V)$, first cohomology vanishing $H^1(K, V) = 0$, the block-matrix rank and
determinant criteria for $d$-generation of $V^u \rtimes K$, and $3$-step generating-chain lifting
in $V^\delta \rtimes K$ for $\delta \le \dim_F V$.

## Main declarations

- Diagonal action and row-action matrices: `Group.diagActionAut` (`_def`, `_toAdd`, `_ofAdd`),
  `Group.gLinearMap` (`_def`, `_apply`, `_one`, `_mul`), `Group.gActionMatrix` (`_def`, `_apply`,
  `_one`, `_eq_toMatrix_transpose`), `Group.repr_smul_eq_vecMul_gActionMatrix`,
  `Group.repr_sub_smul_eq_vecMul_one_sub_gActionMatrix`, `Group.linearSemidirectMatrix`
  (`_def`, `_inl`, `_inr`).
- First cohomology vanishing:
  `Group.IsIrreducibleGModule.exists_smul_sub_eq_of_isCocycle₁_of_isSolvable`.
- Generation criteria for $V^u \rtimes K$:
  `Group.rank_one_sub_gActionMatrix_eq`, `Group.closure_semidirect_eq_top_iff_rank_eq`,
  `Group.closure_pair_semidirect_eq_top_iff_det_ne_zero`, `Group.isDGenerated_semidirect_iff`.
- Three-step generating chain lifting: `Group.exists_semidirect_generating_chain`.
- Sharpness and concrete witnesses: `Group.rank_one_sub_gActionMatrix_punit_eq_zero`,
  `Group.isDGenerated_semidirect_punit_zmod_two`,
  `Group.linearSemidirect_witness_gl_fin_two_zmod_two`.
-/

@[expose] public section

open scoped Matrix

/-! ### Diagonal semidirect product actions and row-action matrices -/

section DiagActionAndMatrices

variable (K V : Type*) [Group K] [AddCommGroup V] [DistribMulAction K V]

/-- Diagonal componentwise action of `K` by automorphisms on `Multiplicative (Fin u → V)`. -/
def Group.diagActionAut (u : ℕ) : K →* MulAut (Multiplicative (Fin u → V)) where
  toFun k :=
    { toFun := fun x ↦ Multiplicative.ofAdd (k • x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (k⁻¹ • x.toAdd)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_mul' := fun x y ↦ by simp [smul_add] }
  map_one' := by ext x i; simp
  map_mul' a b := by ext x i; simp [mul_smul]

theorem Group.diagActionAut_def (u : ℕ) (k : K) (x : Multiplicative (Fin u → V)) :
    Group.diagActionAut K V u k x = Multiplicative.ofAdd (k • x.toAdd) := rfl

@[simp, grind =]
theorem Group.diagActionAut_toAdd (u : ℕ) (k : K) (x : Multiplicative (Fin u → V)) :
    (Group.diagActionAut K V u k x).toAdd = k • x.toAdd := rfl

@[simp]
theorem Group.diagActionAut_ofAdd (u : ℕ) (k : K) (v : Fin u → V) :
    Group.diagActionAut K V u k (Multiplicative.ofAdd v) = Multiplicative.ofAdd (k • v) := rfl

variable {K V}

/-- The $\mathrm{End}_K(V)$-linear map $v \mapsto k \cdot v$ on $V$. -/
def Group.gLinearMap (k : K) : V →ₗ[Group.GEnd K V] V where
  toFun v := k • v
  map_add' := smul_add k
  map_smul' φ v := (Group.GEnd.smul_comm φ k v).symm

theorem Group.gLinearMap_def (k : K) :
    ⇑(Group.gLinearMap (K := K) (V := V) k) = fun v ↦ k • v := rfl

@[simp, grind =]
theorem Group.gLinearMap_apply (k : K) (v : V) : Group.gLinearMap (K := K) k v = k • v := rfl

@[simp]
theorem Group.gLinearMap_one : Group.gLinearMap (K := K) (V := V) 1 = LinearMap.id := by
  ext v; simp

theorem Group.gLinearMap_mul (k₁ k₂ : K) :
    Group.gLinearMap (V := V) (k₁ * k₂) =
      (Group.gLinearMap (V := V) k₁).comp (Group.gLinearMap (V := V) k₂) := by
  ext v; simp [mul_smul]

/-- The row-action matrix of $k \in K$ with respect to an $\mathrm{End}_K(V)$-basis `b` of `V`,
whose `r`-th row is `b.repr (k • b r)`. -/
noncomputable def Group.gActionMatrix {n : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : K) :
    Matrix (Fin n) (Fin n) (Group.GEnd K V) :=
  Matrix.of fun r c ↦ b.repr (k • b r) c

theorem Group.gActionMatrix_def {n : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : K) :
    Group.gActionMatrix b k = Matrix.of fun r c ↦ b.repr (k • b r) c := rfl

@[simp, grind =]
theorem Group.gActionMatrix_apply {n : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : K) (r c : Fin n) :
    Group.gActionMatrix b k r c = b.repr (k • b r) c := rfl

@[simp]
theorem Group.gActionMatrix_one {n : ℕ} (b : Module.Basis (Fin n) (Group.GEnd K V) V) :
    Group.gActionMatrix b (1 : K) = 1 := by
  ext r c; simp [Matrix.one_apply, Finsupp.single_apply]

/-- For finite irreducible `V`, `Group.gActionMatrix b k` equals the transpose of
`LinearMap.toMatrix b b (Group.gLinearMap k)`. -/
theorem Group.gActionMatrix_eq_toMatrix_transpose [Finite V]
    (hV : Group.IsIrreducibleGModule K V) {n : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : K) :
    let _ := hV.gEndField
    Group.gActionMatrix b k = (LinearMap.toMatrix b b (Group.gLinearMap k))ᵀ := by
  dsimp only; let _ := hV.gEndField
  ext r c; simp [LinearMap.toMatrix_apply]

/-- Row-vector action law: coordinates of `k • v` equal `(b.repr v) ᵥ* gActionMatrix b k`. -/
theorem Group.repr_smul_eq_vecMul_gActionMatrix {n : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : K) (v : V) :
    ⇑(b.repr (k • v)) = (b.repr v) ᵥ* Group.gActionMatrix b k := by
  funext c; rw [← b.equivFun_apply]; conv_lhs => rw [← b.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finset.sum_apply]
  simp only [Matrix.vecMul, dotProduct, Group.gActionMatrix_apply, Module.Basis.equivFun_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [← Group.GEnd.smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Difference row-vector action law: coordinates of `v - k • v` equal
`(b.repr v) ᵥ* (1 - gActionMatrix b k)`. -/
theorem Group.repr_sub_smul_eq_vecMul_one_sub_gActionMatrix {n : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : K) (v : V) :
    ⇑(b.repr (v - k • v)) = (b.repr v) ᵥ* (1 - Group.gActionMatrix b k) := by
  funext c
  rw [map_sub, Finsupp.sub_apply, congrFun (Group.repr_smul_eq_vecMul_gActionMatrix b k v) c,
    Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply]

/-- The $(n + u) \times dn$ stacked generation matrix for elements
$\langle w_i, k_i \rangle \in V^u \rtimes K$, with top block $1 - X_{k_i}$ and bottom block
given by the coordinate rows of $w_{i, j}$. -/
noncomputable def Group.linearSemidirectMatrix {n d u : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : Fin d → K) (w : Fin d → (Fin u → V)) :
    Matrix (Fin n ⊕ Fin u) (Fin d × Fin n) (Group.GEnd K V) :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl i => (1 - Group.gActionMatrix b (k p.1)) i p.2
    | Sum.inr j => b.repr (w p.1 j) p.2

theorem Group.linearSemidirectMatrix_def {n d u : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : Fin d → K) (w : Fin d → (Fin u → V)) :
    Group.linearSemidirectMatrix b k w = Matrix.of fun r p ↦ match r with
      | Sum.inl i => (1 - Group.gActionMatrix b (k p.1)) i p.2
      | Sum.inr j => b.repr (w p.1 j) p.2 := rfl

@[simp, grind =]
theorem Group.linearSemidirectMatrix_inl {n d u : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : Fin d → K) (w : Fin d → (Fin u → V))
    (i : Fin n) (p : Fin d × Fin n) :
    Group.linearSemidirectMatrix b k w (Sum.inl i) p =
      (1 - Group.gActionMatrix b (k p.1)) i p.2 := rfl

@[simp, grind =]
theorem Group.linearSemidirectMatrix_inr {n d u : ℕ}
    (b : Module.Basis (Fin n) (Group.GEnd K V) V) (k : Fin d → K) (w : Fin d → (Fin u → V))
    (j : Fin u) (p : Fin d × Fin n) :
    Group.linearSemidirectMatrix b k w (Sum.inr j) p = b.repr (w p.1 j) p.2 := rfl

end DiagActionAndMatrices

/-! ### First cohomology vanishing for faithful irreducible finite solvable linear groups -/

section CohomologyVanishing

open Group groupCohomology

private lemma fixedSubgroup_eq_bot_of_normal {K V : Type*} [Group K] [AddCommGroup V]
    [DistribMulAction K V] [FaithfulSMul K V] (hV : IsIrreducibleGModule K V)
    {N : Subgroup K} [N.Normal] (hN : N ≠ ⊥) :
    ∀ v : V, (∀ n ∈ N, n • v = v) → v = 0 := by
  let VN : AddSubgroup V :=
    { carrier := {v : V | ∀ n ∈ N, n • v = v}
      zero_mem' := fun _ _ ↦ smul_zero _
      add_mem' := fun ha hb n hn ↦ by rw [smul_add, ha n hn, hb n hn]
      neg_mem' := fun ha n hn ↦ by rw [smul_neg, ha n hn] }
  have hVN_inv : ∀ (k : K), ∀ v ∈ VN, k • v ∈ VN := fun k v hv n hn ↦ by
    have hconj : k⁻¹ * n * k ∈ N := by simpa [mul_assoc] using ‹N.Normal›.conj_mem n hn k⁻¹
    calc n • (k • v) = (k * (k⁻¹ * n * k)) • v := by rw [← mul_smul]; group
      _ = k • ((k⁻¹ * n * k) • v) := mul_smul _ _ _
      _ = k • v := by rw [hv _ hconj]
  have hVN_bot : VN = ⊥ := (hV.2 VN hVN_inv).resolve_right fun htop ↦ by
    obtain ⟨n, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
    exact hn1 (Subtype.ext (eq_of_smul_eq_smul (α := V) fun v ↦ by
      simp only [Subgroup.coe_one, one_smul]; exact (htop ▸ trivial : v ∈ VN) n.1 n.2))
  exact fun v hv ↦ AddSubgroup.mem_bot.mp (hVN_bot ▸ hv)

private lemma isPGroup_of_isMinimalNormal_isSolvable {K : Type*} [Group K] [Finite K]
    [Group.IsSolvable K] {N : Subgroup K} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ∃ r : ℕ, r.Prime ∧ IsPGroup r N := by
  have hNnorm : N.Normal := hN.normal
  have hNcomm : IsMulCommutative N := hN.isMulCommutative_of_isSolvable
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot
  let r := (Nat.card N).minFac
  have hr : r.Prime := Nat.minFac_prime (Finite.one_lt_card (α := N)).ne'
  have : Fact r.Prime := ⟨hr⟩
  let S : Subgroup K :=
    { carrier := {x : K | x ∈ N ∧ x ^ r = 1}
      mul_mem' := fun {a b} ha hb ↦ ⟨N.mul_mem ha.1 hb.1, by
        have hcomm : Commute a b := congrArg Subtype.val (mul_comm' (⟨a, ha.1⟩ : N) ⟨b, hb.1⟩)
        rw [hcomm.mul_pow, ha.2, hb.2, mul_one]⟩
      one_mem' := ⟨N.one_mem, one_pow r⟩
      inv_mem' := fun {a} ha ↦ ⟨N.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hSnorm : S.Normal := ⟨fun x hx g ↦
    ⟨hNnorm.conj_mem x hx.1 g, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩
  have hSne : S ≠ ⊥ := by
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := N) r (Nat.minFac_dvd _)
    have haS : (a : K) ∈ S := ⟨a.2, by
      have hp : a ^ r = 1 := ha ▸ pow_orderOf_eq_one a
      exact_mod_cast congrArg Subtype.val hp⟩
    exact Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨⟨a.1, haS⟩, fun h1 ↦ hr.ne_one <| by
      have ha1 : a = 1 := Subtype.ext (congrArg (fun x : S ↦ (x : K)) h1)
      rw [← ha, ha1, orderOf_one]⟩
  have hSN : S = N := (hN.eq_bot_or_eq_self hSnorm (fun _ hx ↦ hx.1)).resolve_left hSne
  exact ⟨r, hr, fun x ↦ ⟨1, by
    have hxS : (x : K) ∈ S := (SetLike.ext_iff.mp hSN (x : K)).mpr x.2
    rw [pow_one]; exact Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact hxS.2)⟩⟩

/-- **First cohomology vanishing ($H^1(K, V) = 0$)**: if a finite nontrivial solvable group `K`
acts faithfully and irreducibly on a finite additive abelian group `V`, then every $1$-cocycle
$\delta : K \to V$ is a coboundary $\delta(k) = v_0 - k \cdot v_0$. -/
theorem Group.IsIrreducibleGModule.exists_smul_sub_eq_of_isCocycle₁_of_isSolvable
    {K V : Type*} [Group K] [Finite K] [Nontrivial K] [Group.IsSolvable K]
    [AddCommGroup V] [DistribMulAction K V] [Finite V] [FaithfulSMul K V]
    (hV : IsIrreducibleGModule K V) {δ : K → V} (hδ : IsCocycle₁ δ) :
    ∃ v₀ : V, ∀ k : K, δ k = v₀ - k • v₀ := by
  classical
  let _ : Field (GEnd K V) := hV.gEndField
  let p := ringChar (GEnd K V)
  have hcharP : CharP (GEnd K V) p := ringChar.charP (GEnd K V)
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have : CharP (GEnd K V) 0 := h0 ▸ hcharP
    have : CharZero (GEnd K V) := CharP.charP_to_charZero (GEnd K V)
    have : Infinite (GEnd K V) := Infinite.of_injective Nat.cast Nat.cast_injective
    exact not_finite (GEnd K V)
  have hp : p.Prime := (CharP.char_is_prime_or_zero (GEnd K V) p).resolve_right hp_ne
  have hexp : ∀ v : V, p • v = 0 := fun v ↦ by
    rw [← Nat.cast_smul_eq_nsmul (GEnd K V), ringChar.Nat.cast_ringChar, zero_smul]
  have hp_dvd_V : p ∣ Nat.card V := by
    have := hV.1; rw [hV.natCard_eq_pow_finrank]
    exact (hV.prime_dvd_natCard_gEnd hp hexp).1.trans (dvd_pow_self _ Module.finrank_pos.ne')
  obtain ⟨A_ns, hAtom, -⟩ :=
    (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup K)).resolve_left top_ne_bot
  have hNmin : PaperLib.Subgroup.IsMinimalNormal A_ns.toSubgroup :=
    (PaperLib.NormalSubgroup.isAtom_iff A_ns).mp hAtom
  let N := A_ns.toSubgroup; have hNnorm : N.Normal := hNmin.normal
  obtain ⟨r, hr, hNr⟩ := isPGroup_of_isMinimalNormal_isSolvable hNmin
  have hrp : r ≠ p := by
    rintro rfl; have : Fact p.Prime := ⟨hp⟩
    obtain ⟨v, hvfix, hvne⟩ := hNr.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hp_dvd_V
      (show (0 : V) ∈ MulAction.fixedPoints N V from fun n ↦ smul_zero (n : K))
    exact hvne (fixedSubgroup_eq_bot_of_normal hV hNmin.ne_bot v fun n hn ↦ hvfix ⟨n, hn⟩).symm
  have hcardN_ne : (Nat.card N : GEnd K V) ≠ 0 := by
    have : Fact r.Prime := ⟨hr⟩; obtain ⟨e, he⟩ := hNr.exists_card_eq; rw [he, Nat.cast_pow]
    refine pow_ne_zero e fun h0 ↦ hrp ?_
    exact ((hr.eq_one_or_self_of_dvd p ((CharP.cast_eq_zero_iff (GEnd K V) p r).mp h0)).resolve_left
      hp.ne_one).symm
  cases nonempty_fintype N
  let c : GEnd K V := (Nat.card N : GEnd K V)⁻¹
  let v₀ : V := c • ∑ n : N, δ (n : K)
  have hδ_N : ∀ m : N, δ (m : K) = v₀ - (m : K) • v₀ := fun m ↦ by
    have hshift : ∑ n : N, δ ((m * n : N) : K) = ∑ n : N, δ (n : K) :=
      Equiv.sum_comp (Equiv.mulLeft m) (fun n : N ↦ δ (n : K))
    have hmul : (m : K) • v₀ = v₀ - δ (m : K) := by
      calc (m : K) • v₀
          = c • ∑ n : N, (m : K) • δ (n : K) := by rw [← GEnd.smul_comm, Finset.smul_sum]
        _ = c • ∑ n : N, (δ ((m * n : N) : K) - δ (m : K)) := by
              congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
              have hmn := hδ (m : K) (n : K); simp only [Subgroup.coe_mul]; rw [hmn]; abel
        _ = c • ((∑ n : N, δ (n : K)) - (Nat.card N) • δ (m : K)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                ← Nat.card_eq_fintype_card, hshift]
        _ = v₀ - (c * (Nat.card N : GEnd K V)) • δ (m : K) := by
              rw [smul_sub, ← Nat.cast_smul_eq_nsmul (GEnd K V), mul_smul]
        _ = v₀ - δ (m : K) := by rw [inv_mul_cancel₀ hcardN_ne, one_smul]
    rw [hmul]; abel
  let δ' : K → V := fun k ↦ δ k - (v₀ - k • v₀)
  have hδ'_coc : IsCocycle₁ δ' := fun a b ↦ by simp only [δ', hδ a b, mul_smul, smul_sub]; abel
  have hδ'_N : ∀ n ∈ N, δ' n = 0 := fun n hn ↦ by simp [δ', hδ_N ⟨n, hn⟩]
  refine ⟨v₀, fun k ↦ sub_eq_zero.mp (fixedSubgroup_eq_bot_of_normal hV hNmin.ne_bot (δ' k) ?_)⟩
  intro n hn
  have hconj : k⁻¹ * n * k ∈ N := by simpa [mul_assoc] using hNnorm.conj_mem n hn k⁻¹
  have h1 : δ' (n * k) = n • δ' k := by rw [hδ'_coc n k, hδ'_N n hn, add_zero]
  have h2 : δ' (k * (k⁻¹ * n * k)) = δ' k := by
    rw [hδ'_coc k (k⁻¹ * n * k), hδ'_N _ hconj, smul_zero, zero_add]
  rw [show k * (k⁻¹ * n * k) = n * k by group, h1] at h2; exact h2

end CohomologyVanishing

/-! ### Block-matrix rank criterion and $d$-generation of $V^u \rtimes K$ -/

section LinearSemidirectGeneration

open Group Module

private def finSumEquivFinTwoProd (n : ℕ) : Fin n ⊕ Fin n ≃ Fin 2 × Fin n where
  toFun := Sum.elim (fun c ↦ (0, c)) (fun c ↦ (1, c))
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv c := by rcases c with c | c <;> simp
  right_inv := fun ⟨i, c⟩ ↦ by fin_cases i <;> simp

private def coordLin {K V : Type*} [Group K] [AddCommGroup V] [DistribMulAction K V] {u : ℕ}
    (y : Fin u → GEnd K V) : (Fin u → V) →+ V where
  toFun x := ∑ j : Fin u, y j • x j
  map_zero' := by simp
  map_add' x₁ x₂ := by simp [smul_add, Finset.sum_add_distrib]

private lemma coordLin_smul {K V : Type*} [Group K] [AddCommGroup V] [DistribMulAction K V]
    {u : ℕ} (y : Fin u → GEnd K V) (g : K) (x : Fin u → V) :
    coordLin y (g • x) = g • coordLin y x := by
  simp only [coordLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ GEnd.smul_comm (y j) g (x j)

private lemma vecMul_linearSemidirectMatrix_eq_zero_iff {K V : Type*} [Group K] [AddCommGroup V]
    [DistribMulAction K V] {n d u : ℕ} (b : Basis (Fin n) (GEnd K V) V)
    (k : Fin d → K) (w : Fin d → (Fin u → V)) (z : Fin n ⊕ Fin u → GEnd K V) :
    z ᵥ* linearSemidirectMatrix b k w = 0 ↔
      ∀ i : Fin d, (b.repr.symm (Finsupp.equivFunOnFinite.symm (z ∘ Sum.inl)) -
        k i • b.repr.symm (Finsupp.equivFunOnFinite.symm (z ∘ Sum.inl))) +
          coordLin (z ∘ Sum.inr) (w i) = 0 := by
  let v₀ : V := b.repr.symm (Finsupp.equivFunOnFinite.symm (z ∘ Sum.inl))
  have hv₀ : ∀ c : Fin n, b.repr v₀ c = z (Sum.inl c) := fun c ↦ by simp [v₀]
  have hentry : ∀ (i : Fin d) (c : Fin n),
      (z ᵥ* linearSemidirectMatrix b k w) (i, c) =
        b.repr ((v₀ - k i • v₀) + coordLin (z ∘ Sum.inr) (w i)) c := fun i c ↦ by
    rw [← b.equivFun_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, map_add,
      Pi.add_apply, b.equivFun_apply,
      congrFun (repr_sub_smul_eq_vecMul_one_sub_gActionMatrix b (k i) v₀) c,
      Matrix.vecMul, dotProduct, coordLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
      Finset.sum_apply]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [linearSemidirectMatrix_inl, hv₀]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [linearSemidirectMatrix_inr, b.equivFun_apply, Function.comp_apply, map_smul,
          Finsupp.smul_apply, smul_eq_mul]
  exact ⟨fun hz i ↦ b.repr.injective <| Finsupp.ext fun c ↦ by
      rw [map_zero, Finsupp.zero_apply, ← hentry i c, hz, Pi.zero_apply],
    fun h ↦ funext fun ⟨i, c⟩ ↦ by
      rw [hentry i c, h i, map_zero, Finsupp.zero_apply, Pi.zero_apply]⟩

private lemma rank_eq_card_rows_iff_forall_vecMul {m n F : Type*} [Field F]
    [Fintype m] [Fintype n] (M : Matrix m n F) :
    M.rank = Fintype.card m ↔ ∀ z : m → F, z ᵥ* M = 0 → z = 0 := by
  have hli_iff : LinearIndependent F M.row ↔ ∀ z : m → F, z ᵥ* M = 0 → z = 0 := by
    rw [Fintype.linearIndependent_iff]
    refine ⟨fun h z hz ↦ funext (h z ?_), fun h z hz ↦ congrFun (h z ?_)⟩ <;>
    · funext c
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hz c
  rw [← hli_iff]
  exact ⟨fun hrank ↦ (linearIndependent_iff_card_eq_finrank_span (R := F) (b := M.row)).mpr
    (by rw [Set.finrank, ← M.rank_eq_finrank_span_row, hrank]), fun hli ↦ hli.rank_matrix⟩

private lemma det_ne_zero_iff_rank_eq_card' {α F : Type*} [Field F] [Fintype α] [DecidableEq α]
    (M : Matrix α α F) : M.det ≠ 0 ↔ M.rank = Fintype.card α := by
  refine ⟨Matrix.rank_of_det_ne_zero, fun hrank ↦ ?_⟩
  have hli : LinearIndependent F M.row :=
    (linearIndependent_iff_card_eq_finrank_span (R := F) (b := M.row)).mpr
      (by rw [Set.finrank, ← M.rank_eq_finrank_span_row, hrank])
  let b : Basis α F (α → F) := Basis.mk hli
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Module.finrank_fintype_fun_eq_card])).ge
  rw [← Matrix.det_transpose, show Mᵀ = (Pi.basisFun F α).toMatrix b by
    ext i j; simp [b, Basis.toMatrix_apply, Basis.coe_mk]]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (@isUnit_of_invertible _ _ _ ((Pi.basisFun F α).invertibleToMatrix b)))

private lemma linearIndependent_pair_of_isCompl {α β γ F : Type*} [Field F]
    [Fintype α] [Fintype β] {f : α → (γ → F)} {g : β → (γ → F)}
    {U : Submodule F (γ → F)} (hf : LinearIndependent F f) (hg : LinearIndependent F g)
    (hgU : ∀ j, g j ∈ U) (hU : IsCompl (Submodule.span F (Set.range f)) U)
    {c₁ : α → F} {c₂ : β → F} (hsum : (∑ i, c₁ i • f i) + (∑ j, c₂ j • g j) = 0) :
    (∀ i, c₁ i = 0) ∧ (∀ j, c₂ j = 0) := by
  have hS : ∑ i, c₁ i • f i ∈ Submodule.span F (Set.range f) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hUmem : ∑ j, c₂ j • g j ∈ U := Submodule.sum_mem U fun j _ ↦ U.smul_mem _ (hgU j)
  have h1 : ∑ i, c₁ i • f i = 0 := by
    have hmem : ∑ i, c₁ i • f i ∈ Submodule.span F (Set.range f) ⊓ U :=
      ⟨hS, by rw [eq_neg_of_add_eq_zero_left hsum]; exact U.neg_mem hUmem⟩
    rwa [hU.inf_eq_bot, Submodule.mem_bot] at hmem
  have h2 : ∑ j, c₂ j • g j = 0 := by rwa [h1, zero_add] at hsum
  exact ⟨Fintype.linearIndependent_iff.mp hf c₁ h1, Fintype.linearIndependent_iff.mp hg c₂ h2⟩

private lemma exists_gEnd_nonzero_vanishing_of_proper_invariant {K V : Type*} [Group K]
    [AddCommGroup V] [DistribMulAction K V] [Finite V] (hV : IsIrreducibleGModule K V) {u : ℕ}
    {W : AddSubgroup (Fin u → V)} (hWinv : ∀ (g : K), ∀ x ∈ W, g • x ∈ W) (hWne : W ≠ ⊤) :
    ∃ y : Fin u → GEnd K V, y ≠ 0 ∧ ∀ x ∈ W, coordLin y x = 0 := by
  classical
  let P : Set (AddSubgroup (Fin u → V)) :=
    {U | W ≤ U ∧ U ≠ ⊤ ∧ ∀ (g : K), ∀ x ∈ U, g • x ∈ U}
  have : Finite (AddSubgroup (Fin u → V)) :=
    Finite.of_injective (fun U : AddSubgroup (Fin u → V) ↦ (U : Set (Fin u → V)))
      SetLike.coe_injective
  obtain ⟨M, ⟨hWM, hMne, hMinv⟩, hMmax⟩ :=
    Set.Finite.exists_maximal (Set.toFinite P) ⟨W, le_rfl, hWne, hWinv⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin u, ¬ AddSubgroup.map
      (AddMonoidHom.single (fun _ : Fin u ↦ V) j₀) ⊤ ≤ M := by
    by_contra hall; push Not at hall; apply hMne; rw [eq_top_iff]; intro x _
    rw [← Finset.univ_sum_single x]
    exact AddSubgroup.sum_mem M fun j _ ↦ hall j (AddSubgroup.mem_map.mpr ⟨x j, trivial, rfl⟩)
  let ι : V →+ (Fin u → V) := AddMonoidHom.single (fun _ : Fin u ↦ V) j₀
  have hι_smul : ∀ (g : K) (v : V), ι (g • v) = g • ι v := fun g v ↦ by
    ext i; by_cases hi : i = j₀ <;> simp [ι, hi]
  let I : AddSubgroup (Fin u → V) := AddSubgroup.map ι ⊤
  have hI_inf_M : I ⊓ M = ⊥ := by
    let K' : AddSubgroup V := M.comap ι
    have hK'_bot : K' = ⊥ := (hV.2 K' fun g v hv ↦ by
      change ι (g • v) ∈ M; rw [hι_smul]; exact hMinv g _ hv).resolve_right fun htop ↦ hj₀ <| by
      rintro _ ⟨v, -, rfl⟩; exact (htop ▸ trivial : v ∈ K')
    rw [eq_bot_iff]; rintro _ ⟨⟨v, -, rfl⟩, hvM⟩
    have hvK' : v ∈ K' := hvM
    have hv0 : v = 0 := AddSubgroup.mem_bot.mp (hK'_bot ▸ hvK')
    rw [hv0, map_zero]; exact AddSubgroup.zero_mem _
  have hI_sup_M : I ⊔ M = ⊤ := by
    by_contra hne
    have hIM_mem : I ⊔ M ∈ P := ⟨hWM.trans le_sup_right, hne, fun g x hx ↦ by
      obtain ⟨_, ⟨v, -, rfl⟩, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      exact AddSubgroup.mem_sup.mpr
        ⟨g • ι v, ⟨g • v, trivial, hι_smul g v⟩, g • b, hMinv g b hb, (smul_add g _ b).symm⟩⟩
    exact hj₀ (le_sup_left.trans (hMmax hIM_mem le_sup_right))
  have hdecomp : ∀ x : Fin u → V, ∃! v : V, x - ι v ∈ M := fun x ↦ by
    obtain ⟨_, ⟨v, -, rfl⟩, m, hm, hvm⟩ := AddSubgroup.mem_sup.mp (hI_sup_M ▸ trivial : x ∈ I ⊔ M)
    refine ⟨v, by simpa [← hvm] using hm, fun v' hv' ↦ ?_⟩
    have hdiff : ι (v - v') ∈ I ⊓ M := ⟨⟨v - v', trivial, rfl⟩, by
      have h1 : (x - ι v') - (x - ι v) = ι (v - v') := by rw [map_sub]; abel
      rw [← h1]; exact M.sub_mem hv' (by simpa [← hvm] using hm)⟩
    rw [hI_inf_M, AddSubgroup.mem_bot] at hdiff
    exact (sub_eq_zero.mp (by simpa [ι] using congrFun hdiff j₀)).symm
  let L : (Fin u → V) →+ V :=
    { toFun := fun x ↦ (hdecomp x).choose
      map_zero' := (hdecomp 0).unique (hdecomp 0).choose_spec.1 (by simp)
      map_add' := fun x₁ x₂ ↦ (hdecomp (x₁ + x₂)).unique (hdecomp (x₁ + x₂)).choose_spec.1 <| by
        have hadd := M.add_mem (hdecomp x₁).choose_spec.1 (hdecomp x₂).choose_spec.1
        rwa [show (x₁ - ι (hdecomp x₁).choose) + (x₂ - ι (hdecomp x₂).choose) =
            x₁ + x₂ - ι ((hdecomp x₁).choose + (hdecomp x₂).choose) by rw [map_add]; abel] at hadd }
  have hL_eq : ∀ (x : Fin u → V) (v : V), x - ι v ∈ M → L x = v :=
    fun x v hv ↦ (hdecomp x).unique (hdecomp x).choose_spec.1 hv
  have hL_smul : ∀ (g : K) (x : Fin u → V), L (g • x) = g • L x := fun g x ↦
    hL_eq (g • x) (g • L x) (by
      have h := hMinv g (x - ι (L x)) (hdecomp x).choose_spec.1; rwa [smul_sub, ← hι_smul] at h)
  let y : Fin u → GEnd K V := fun j ↦
    ⟨L.comp (AddMonoidHom.single (fun _ : Fin u ↦ V) j), fun g v ↦ by
      have hs : Pi.single (M := fun _ : Fin u ↦ V) j (g • v) = g • Pi.single j v := by
        ext i; by_cases hi : i = j <;> simp [hi]
      change L (Pi.single j (g • v)) = g • L (Pi.single j v); rw [hs, hL_smul]⟩
  refine ⟨y, fun hy0 ↦ ?_, fun x hx ↦ ?_⟩
  · have := hV.1; obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h0 : (y j₀).1 v = 0 := by rw [congrFun hy0 j₀]; rfl
    exact hv ((hL_eq (ι v) v (by simp)).symm.trans h0)
  · rw [← hL_eq x 0 (by simpa using hWM hx)]
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
    rfl

/-- **Full rank of the difference-action block row**: if $k_1, \dots, k_d$ generate a nontrivial
group `K` acting faithfully and irreducibly on finite `V`, then the $n \times dn$ block row
$(1 - X_{k_1} \;\; \cdots \;\; 1 - X_{k_d})$ has full rank $n$. -/
theorem Group.rank_one_sub_gActionMatrix_eq
    {K V : Type*} [Group K] [Nontrivial K] [AddCommGroup V] [DistribMulAction K V]
    [Finite V] [FaithfulSMul K V] (hV : IsIrreducibleGModule K V) {n d : ℕ}
    (b : Basis (Fin n) (GEnd K V) V) {k : Fin d → K}
    (hk : Subgroup.closure (Set.range k) = ⊤) :
    let _ := hV.gEndField
    Matrix.rank (Matrix.of fun (i : Fin n) (p : Fin d × Fin n) ↦
      (1 - gActionMatrix b (k p.1)) i p.2) = n := by
  dsimp only; let _ := hV.gEndField
  let A : Matrix (Fin n) (Fin d × Fin n) (GEnd K V) :=
    Matrix.of fun i p ↦ (1 - gActionMatrix b (k p.1)) i p.2
  refine ((rank_eq_card_rows_iff_forall_vecMul A).mpr fun x hx ↦ ?_).trans (Fintype.card_fin n)
  let v : V := b.repr.symm (Finsupp.equivFunOnFinite.symm x)
  have hv_repr : ∀ c : Fin n, b.repr v c = x c := fun c ↦ by simp [v]
  have hfix_k : ∀ i : Fin d, k i • v = v := fun i ↦ by
    have hsub : b.repr (v - k i • v) = 0 := Finsupp.ext fun c ↦ by
      rw [congrFun (repr_sub_smul_eq_vecMul_one_sub_gActionMatrix b (k i) v) c,
        Matrix.vecMul, dotProduct, Finsupp.zero_apply]
      have hxc := congrFun hx (i, c)
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply] at hxc; simpa [A, hv_repr] using hxc
    exact (sub_eq_zero.mp (b.repr.injective (hsub.trans (map_zero b.repr).symm))).symm
  have hstab : MulAction.stabilizer K v = ⊤ := eq_top_iff.mpr <|
    hk ▸ (Subgroup.closure_le _).mpr <| by rintro _ ⟨i, rfl⟩; exact hfix_k i
  have hv0 : v = 0 := fixedSubgroup_eq_bot_of_normal hV (N := ⊤) top_ne_bot v fun g _ ↦
    (hstab ▸ trivial : g ∈ MulAction.stabilizer K v)
  funext c; rw [← hv_repr c, hv0, map_zero, Finsupp.zero_apply, Pi.zero_apply]

private lemma closure_semidirect_imp_vecMul_eq_zero
    {K V : Type*} [Group K] [Nontrivial K] [AddCommGroup V] [DistribMulAction K V]
    [FaithfulSMul K V] (hV : IsIrreducibleGModule K V) {n d u : ℕ}
    (b : Basis (Fin n) (GEnd K V) V) (k : Fin d → K) (w : Fin d → (Fin u → V))
    (hH : Subgroup.closure (Set.range fun i : Fin d ↦
      (⟨Multiplicative.ofAdd (w i), k i⟩ :
        SemidirectProduct (Multiplicative (Fin u → V)) K (diagActionAut K V u))) = ⊤)
    (z : Fin n ⊕ Fin u → GEnd K V) (hz : z ᵥ* linearSemidirectMatrix b k w = 0) : z = 0 := by
  let G := SemidirectProduct (Multiplicative (Fin u → V)) K (diagActionAut K V u)
  have hrel := (vecMul_linearSemidirectMatrix_eq_zero_iff b k w z).mp hz
  let v₀ : V := b.repr.symm (Finsupp.equivFunOnFinite.symm (z ∘ Sum.inl))
  let L := coordLin (z ∘ Sum.inr)
  let T : Subgroup G :=
    { carrier := {x : G | (v₀ - x.right • v₀) + L x.left.toAdd = 0}
      one_mem' := by simp [L]
      mul_mem' := fun {a b} ha hb ↦ by
        change (v₀ - (a.right * b.right) • v₀) + L (a.left.toAdd + a.right • b.left.toAdd) = 0
        rw [map_add, coordLin_smul, mul_smul]
        have h1 : (v₀ - a.right • (b.right • v₀)) + (L a.left.toAdd + a.right • L b.left.toAdd) =
            ((v₀ - a.right • v₀) + L a.left.toAdd) +
              a.right • ((v₀ - b.right • v₀) + L b.left.toAdd) := by rw [smul_add, smul_sub]; abel
        rw [h1, ha, hb, smul_zero, add_zero]
      inv_mem' := fun {a} ha ↦ by
        change (v₀ - a.right⁻¹ • v₀) + L (a.right⁻¹ • (-a.left.toAdd)) = 0
        rw [coordLin_smul, map_neg, smul_neg]
        have h1 : (v₀ - a.right⁻¹ • v₀) + -(a.right⁻¹ • L a.left.toAdd) =
            -(a.right⁻¹ • ((v₀ - a.right • v₀) + L a.left.toAdd)) := by
          rw [smul_add, smul_sub, inv_smul_smul]; abel
        rw [h1, ha, smul_zero, neg_zero] }
  have hT : T = ⊤ := eq_top_iff.mpr <| by
    rw [← hH]; exact (Subgroup.closure_le T).mpr (by rintro _ ⟨i, rfl⟩; exact hrel i)
  have hv₀ : v₀ = 0 := fixedSubgroup_eq_bot_of_normal hV (N := ⊤) top_ne_bot v₀ fun g _ ↦ by
    have hg : (⟨Multiplicative.ofAdd 0, g⟩ : G) ∈ T := hT ▸ trivial
    change (v₀ - g • v₀) + L 0 = 0 at hg; rw [map_zero, add_zero] at hg
    exact (sub_eq_zero.mp hg).symm
  funext p; rcases p with c | j
  · have h0 : b.repr v₀ c = 0 := by rw [hv₀, map_zero, Finsupp.zero_apply]
    simpa [v₀] using h0
  · ext v
    have hj : (⟨Multiplicative.ofAdd (Pi.single j v), 1⟩ : G) ∈ T := hT ▸ trivial
    change (v₀ - (1 : K) • v₀) + L (Pi.single j v) = 0 at hj
    rw [one_smul, sub_self, zero_add] at hj
    have hsingle : L (Pi.single j v) = z (Sum.inr j) • v := by
      simp only [L, coordLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply]
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
        (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]
    rw [hsingle] at hj; exact hj

private lemma vecMul_eq_zero_imp_closure_semidirect
    {K V : Type*} [Group K] [Finite K] [Nontrivial K] [Group.IsSolvable K]
    [AddCommGroup V] [DistribMulAction K V] [Finite V] [FaithfulSMul K V]
    (hV : IsIrreducibleGModule K V) {n d u : ℕ} (b : Basis (Fin n) (GEnd K V) V)
    {k : Fin d → K} (hk : Subgroup.closure (Set.range k) = ⊤) (w : Fin d → (Fin u → V))
    (hrank : ∀ z : Fin n ⊕ Fin u → GEnd K V, z ᵥ* linearSemidirectMatrix b k w = 0 → z = 0) :
    Subgroup.closure (Set.range fun i : Fin d ↦
      (⟨Multiplicative.ofAdd (w i), k i⟩ :
        SemidirectProduct (Multiplicative (Fin u → V)) K (diagActionAut K V u))) = ⊤ := by
  let G := SemidirectProduct (Multiplicative (Fin u → V)) K (diagActionAut K V u)
  let H : Subgroup G := Subgroup.closure (Set.range fun i : Fin d ↦
    (⟨Multiplicative.ofAdd (w i), k i⟩ : G))
  have hsurj_H : ∀ g : K, ∃ u_g : Fin u → V, (⟨Multiplicative.ofAdd u_g, g⟩ : G) ∈ H := by
    have hmap : H.map SemidirectProduct.rightHom = ⊤ := by
      rw [MonoidHom.map_closure, ← Set.range_comp]; exact hk
    intro g; obtain ⟨x, hxH, hxg⟩ := Subgroup.mem_map.mp (hmap.symm ▸ Subgroup.mem_top g)
    have hxg' : x.right = g := hxg
    exact ⟨x.left.toAdd, by
      rwa [show (⟨Multiplicative.ofAdd x.left.toAdd, g⟩ : G) = x from
        SemidirectProduct.ext (by simp) hxg'.symm]⟩
  let W : AddSubgroup (Fin u → V) :=
    { carrier := {x : Fin u → V | (⟨Multiplicative.ofAdd x, 1⟩ : G) ∈ H}
      zero_mem' := H.one_mem
      add_mem' := fun ha hb ↦ by simpa using H.mul_mem ha hb
      neg_mem' := fun ha ↦ by simpa using H.inv_mem ha }
  have hWinv : ∀ (g : K), ∀ x ∈ W, g • x ∈ W := fun g x hx ↦ by
    obtain ⟨u_g, hu_g⟩ := hsurj_H g
    have hconj := H.mul_mem (H.mul_mem hu_g hx) (H.inv_mem hu_g)
    have heq : (⟨Multiplicative.ofAdd u_g, g⟩ : G) * ⟨Multiplicative.ofAdd x, 1⟩ *
        (⟨Multiplicative.ofAdd u_g, g⟩ : G)⁻¹ = ⟨Multiplicative.ofAdd (g • x), 1⟩ := by
      apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
          SemidirectProduct.mul_right, diagActionAut_toAdd, toAdd_mul, toAdd_ofAdd, toAdd_inv,
          mul_one]
        rw [smul_inv_smul]; abel
      · simp
    rwa [heq] at hconj
  have hWtop : W = ⊤ := by
    by_contra hWne
    obtain ⟨y, hyne, hyW⟩ := exists_gEnd_nonzero_vanishing_of_proper_invariant hV hWinv hWne
    have hL_well : ∀ (g : K) (u₁ u₂ : Fin u → V),
        (⟨Multiplicative.ofAdd u₁, g⟩ : G) ∈ H → (⟨Multiplicative.ofAdd u₂, g⟩ : G) ∈ H →
          coordLin y u₁ = coordLin y u₂ := fun g u₁ u₂ h₁ h₂ ↦ by
      have hdiff := H.mul_mem h₁ (H.inv_mem h₂)
      have hmemW : u₁ - u₂ ∈ W := by
        have heq : (⟨Multiplicative.ofAdd u₁, g⟩ : G) *
            (⟨Multiplicative.ofAdd u₂, g⟩ : G)⁻¹ = ⟨Multiplicative.ofAdd (u₁ - u₂), 1⟩ := by
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective
            change u₁ + g • (g⁻¹ • (-u₂)) = u₁ - u₂; rw [smul_inv_smul, sub_eq_add_neg]
          · simp
        rwa [heq] at hdiff
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hyW _ hmemW)
    let δ : K → V := fun g ↦ coordLin y (hsurj_H g).choose
    have hδ_coc : groupCohomology.IsCocycle₁ δ := fun a b ↦ by
      have hmul := H.mul_mem (hsurj_H a).choose_spec (hsurj_H b).choose_spec
      have heq : (⟨Multiplicative.ofAdd (hsurj_H a).choose, a⟩ : G) *
          ⟨Multiplicative.ofAdd (hsurj_H b).choose, b⟩ =
          ⟨Multiplicative.ofAdd ((hsurj_H a).choose + a • (hsurj_H b).choose), a * b⟩ :=
        SemidirectProduct.ext (Multiplicative.toAdd.injective rfl) rfl
      rw [heq] at hmul
      rw [show δ (a * b) = coordLin y ((hsurj_H a).choose + a • (hsurj_H b).choose) from
        hL_well (a * b) _ _ (hsurj_H (a * b)).choose_spec hmul, map_add, coordLin_smul, add_comm]
    obtain ⟨v₀, hv₀⟩ := hV.exists_smul_sub_eq_of_isCocycle₁_of_isSolvable hδ_coc
    let z : Fin n ⊕ Fin u → GEnd K V := Sum.elim (⇑(b.repr (-v₀))) y
    have hz0 : z ᵥ* linearSemidirectMatrix b k w = 0 := by
      rw [vecMul_linearSemidirectMatrix_eq_zero_iff]; intro i
      have hwi : coordLin y (w i) = v₀ - k i • v₀ := by
        rw [hL_well (k i) (w i) _ (Subgroup.subset_closure ⟨i, rfl⟩)
          (hsurj_H (k i)).choose_spec]; exact hv₀ (k i)
      have hv₀' : b.repr.symm (Finsupp.equivFunOnFinite.symm (z ∘ Sum.inl)) = -v₀ := by
        rw [show Finsupp.equivFunOnFinite.symm (z ∘ Sum.inl) = b.repr (-v₀) by ext c; simp [z],
          b.repr.symm_apply_apply]
      rw [hv₀']; change (-v₀ - k i • (-v₀)) + coordLin y (w i) = 0; rw [hwi, smul_neg]; abel
    exact hyne (funext fun j ↦ congrFun (hrank z hz0) (Sum.inr j))
  rw [eq_top_iff]; intro x _
  obtain ⟨u_g, hu_g⟩ := hsurj_H x.right
  have hdiff : x.left.toAdd - u_g ∈ W := hWtop ▸ trivial
  have hmul : (⟨Multiplicative.ofAdd (x.left.toAdd - u_g), 1⟩ : G) *
      ⟨Multiplicative.ofAdd u_g, x.right⟩ = x := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change (x.left.toAdd - u_g) + (1 : K) • u_g = x.left.toAdd; rw [one_smul, sub_add_cancel]
    · exact one_mul x.right
  rw [← hmul]; exact H.mul_mem hdiff hu_g

/-- **Block-matrix rank criterion for generation of $V^u \rtimes K$**: for finite nontrivial
solvable `K` acting faithfully and irreducibly on finite `V`, if `k` generates `K`, then
$\langle \langle w_1, k_1 \rangle, \dots, \langle w_d, k_d \rangle \rangle = V^u \rtimes K$ iff
the stacked $(n + u) \times dn$ matrix `Group.linearSemidirectMatrix b k w` has full rank
$n + u$. -/
theorem Group.closure_semidirect_eq_top_iff_rank_eq
    {K V : Type*} [Group K] [Finite K] [Nontrivial K] [Group.IsSolvable K]
    [AddCommGroup V] [DistribMulAction K V] [Finite V] [FaithfulSMul K V]
    (hV : IsIrreducibleGModule K V) {n d u : ℕ}
    (b : Basis (Fin n) (GEnd K V) V) {k : Fin d → K}
    (hk : Subgroup.closure (Set.range k) = ⊤) (w : Fin d → (Fin u → V)) :
    let _ := hV.gEndField
    Subgroup.closure (Set.range fun i : Fin d ↦
        (⟨Multiplicative.ofAdd (w i), k i⟩ :
          SemidirectProduct (Multiplicative (Fin u → V)) K (diagActionAut K V u))) = ⊤ ↔
      (linearSemidirectMatrix b k w).rank = n + u := by
  dsimp only; let _ := hV.gEndField
  rw [show n + u = Fintype.card (Fin n ⊕ Fin u) by simp, rank_eq_card_rows_iff_forall_vecMul]
  exact ⟨closure_semidirect_imp_vecMul_eq_zero hV b k w,
    vecMul_eq_zero_imp_closure_semidirect hV b hk w⟩

/-- **2-generator determinant criterion**: when `Subgroup.closure {k₁, k₂} = ⊤`, two lifts
$\langle w_1, k_1 \rangle, \langle w_2, k_2 \rangle$ generate $V^n \rtimes K$ iff the $2n \times 2n$
block matrix $\begin{pmatrix} 1 - X_{k_1} & 1 - X_{k_2} \\ B_1 & B_2 \end{pmatrix}$ is
nonsingular. -/
theorem Group.closure_pair_semidirect_eq_top_iff_det_ne_zero
    {K V : Type*} [Group K] [Finite K] [Nontrivial K] [Group.IsSolvable K]
    [AddCommGroup V] [DistribMulAction K V] [Finite V] [FaithfulSMul K V]
    (hV : IsIrreducibleGModule K V) {n : ℕ} (b : Basis (Fin n) (GEnd K V) V)
    {k₁ k₂ : K} (hk : Subgroup.closure ({k₁, k₂} : Set K) = ⊤) (w₁ w₂ : Fin n → V) :
    let _ := hV.gEndField
    Subgroup.closure
        ({⟨Multiplicative.ofAdd w₁, k₁⟩, ⟨Multiplicative.ofAdd w₂, k₂⟩} :
          Set (SemidirectProduct (Multiplicative (Fin n → V)) K (diagActionAut K V n))) = ⊤ ↔
      (Matrix.fromBlocks (1 - gActionMatrix b k₁) (1 - gActionMatrix b k₂)
        (Matrix.of fun j c ↦ b.repr (w₁ j) c) (Matrix.of fun j c ↦ b.repr (w₂ j) c)).det ≠ 0 := by
  dsimp only; let _ := hV.gEndField
  let k : Fin 2 → K := ![k₁, k₂]; let w : Fin 2 → (Fin n → V) := ![w₁, w₂]
  have hrk : Set.range k = ({k₁, k₂} : Set K) := by ext x; simp [k, eq_comm]; tauto
  have hrw : (Set.range fun i : Fin 2 ↦
      (⟨Multiplicative.ofAdd (w i), k i⟩ :
        SemidirectProduct (Multiplicative (Fin n → V)) K (diagActionAut K V n))) =
      {⟨Multiplicative.ofAdd w₁, k₁⟩, ⟨Multiplicative.ofAdd w₂, k₂⟩} := by
    ext x; simp [k, w, Fin.exists_fin_two, eq_comm]
  have hsub : (linearSemidirectMatrix b k w).submatrix (Equiv.refl _) (finSumEquivFinTwoProd n) =
      Matrix.fromBlocks (1 - gActionMatrix b k₁) (1 - gActionMatrix b k₂)
        (Matrix.of fun j c ↦ b.repr (w₁ j) c) (Matrix.of fun j c ↦ b.repr (w₂ j) c) := by
    ext (i | j) (c | c) <;> simp [finSumEquivFinTwoProd, k, w]
  have hiff : Subgroup.closure (Set.range fun i : Fin 2 ↦
      (⟨Multiplicative.ofAdd (w i), k i⟩ :
        SemidirectProduct (Multiplicative (Fin n → V)) K (diagActionAut K V n))) = ⊤ ↔
      (linearSemidirectMatrix b k w).rank = n + n :=
    closure_semidirect_eq_top_iff_rank_eq hV b (hrk.symm ▸ hk) w
  rw [← hrw, hiff, det_ne_zero_iff_rank_eq_card', ← hsub, Matrix.rank_submatrix]; simp

/-- **Exact $d$-generation threshold for $V^u \rtimes K$**: for a finite nontrivial solvable
group `K` acting faithfully and irreducibly on finite `V` with `IsDGenerated K d` and `1 ≤ d`,
the semidirect product $V^u \rtimes K$ is $d$-generated iff
$u \le (\dim_{\mathrm{End}_K(V)} V) \cdot (d - 1)$. -/
theorem Group.isDGenerated_semidirect_iff
    {K V : Type*} [Group K] [Finite K] [Nontrivial K] [Group.IsSolvable K]
    [AddCommGroup V] [DistribMulAction K V] [Finite V] [FaithfulSMul K V]
    (hV : IsIrreducibleGModule K V) {d u : ℕ} (hKd : IsDGenerated K d) (hd : 1 ≤ d) :
    IsDGenerated (SemidirectProduct (Multiplicative (Fin u → V)) K (diagActionAut K V u)) d ↔
      u ≤ Module.finrank (GEnd K V) V * (d - 1) := by
  let _ := hV.gEndField
  let n := Module.finrank (GEnd K V) V
  let b : Basis (Fin n) (GEnd K V) V := Module.finBasis (GEnd K V) V
  let G := SemidirectProduct (Multiplicative (Fin u → V)) K (diagActionAut K V u)
  have hmul : d * n = n + n * (d - 1) := by
    cases d with | zero => omega | succ d' => simp only [Nat.add_sub_cancel]; ring
  constructor
  · intro hGd; obtain ⟨g, hg⟩ := isDGenerated_iff_exists_fin_range.mp hGd
    let k : Fin d → K := fun i ↦ (g i).right
    let w : Fin d → (Fin u → V) := fun i ↦ (g i).left.toAdd
    have hk : Subgroup.closure (Set.range k) = ⊤ := by
      have hmap : (Subgroup.closure (Set.range g)).map SemidirectProduct.rightHom = ⊤ := by
        rw [hg, Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective]
      rwa [MonoidHom.map_closure, ← Set.range_comp] at hmap
    have hg_eq : (fun i : Fin d ↦ (⟨Multiplicative.ofAdd (w i), k i⟩ : G)) = g :=
      funext fun i ↦ SemidirectProduct.ext (by simp [w]) rfl
    have hiff : Subgroup.closure (Set.range fun i : Fin d ↦
        (⟨Multiplicative.ofAdd (w i), k i⟩ : G)) = ⊤ ↔
        (linearSemidirectMatrix b k w).rank = n + u :=
      closure_semidirect_eq_top_iff_rank_eq hV b hk w
    have hle : n + u ≤ d * n := by
      rw [← hiff.mp (hg_eq.symm ▸ hg)]
      simpa [Fintype.card_prod, Fintype.card_fin] using
        (linearSemidirectMatrix b k w).rank_le_card_width
    change u ≤ n * (d - 1); omega
  · intro hu; change u ≤ n * (d - 1) at hu
    obtain ⟨k, hk⟩ := isDGenerated_iff_exists_fin_range.mp hKd
    let A : Matrix (Fin n) (Fin d × Fin n) (GEnd K V) :=
      Matrix.of fun i p ↦ (1 - gActionMatrix b (k p.1)) i p.2
    have hAli : LinearIndependent (GEnd K V) A.row :=
      (linearIndependent_iff_card_eq_finrank_span (R := GEnd K V) (b := A.row)).mpr
        (by rw [Set.finrank, ← A.rank_eq_finrank_span_row,
          rank_one_sub_gActionMatrix_eq hV b hk, Fintype.card_fin])
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (Submodule.span (GEnd K V) (Set.range A.row))
    have hdimU : u ≤ Module.finrank (GEnd K V) U := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hU
      rw [finrank_span_eq_card hAli, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum; omega
    let bU := Module.finBasis (GEnd K V) U
    let gU : Fin u → (Fin d × Fin n → GEnd K V) := fun j ↦ (bU (Fin.castLE hdimU j) : _)
    let w : Fin d → (Fin u → V) := fun i j ↦
      b.repr.symm (Finsupp.equivFunOnFinite.symm fun c ↦ gU j (i, c))
    refine isDGenerated_iff_exists_fin_range.mpr
      ⟨fun i ↦ ⟨Multiplicative.ofAdd (w i), k i⟩, ?_⟩
    have hiff : Subgroup.closure (Set.range fun i : Fin d ↦
        (⟨Multiplicative.ofAdd (w i), k i⟩ : G)) = ⊤ ↔
        (linearSemidirectMatrix b k w).rank = n + u :=
      closure_semidirect_eq_top_iff_rank_eq hV b hk w
    rw [hiff, show n + u = Fintype.card (Fin n ⊕ Fin u) by simp,
      rank_eq_card_rows_iff_forall_vecMul]
    intro z hz
    have hbot_row : ∀ j : Fin u, (linearSemidirectMatrix b k w).row (Sum.inr j) = gU j :=
      fun j ↦ by funext ⟨i, c⟩; simp [w, gU]
    have hsum0 : (∑ r : Fin n, z (Sum.inl r) • A.row r) +
        (∑ j : Fin u, z (Sum.inr j) • gU j) = 0 := by
      funext ⟨i, c⟩; have hzc := congrFun hz (i, c)
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hzc
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hzc]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hbot_row j]; rfl
    have hgU_li : LinearIndependent (GEnd K V) gU :=
      (bU.linearIndependent.comp (Fin.castLE hdimU) (Fin.castLE_injective hdimU)).map'
        U.subtype U.ker_subtype
    obtain ⟨htop_z, hbot_z⟩ := linearIndependent_pair_of_isCompl hAli hgU_li
      (fun j ↦ (bU (Fin.castLE hdimU j)).2) hU hsum0
    funext p; rcases p with r | j
    · exact htop_z r
    · exact hbot_z j

end LinearSemidirectGeneration

/-! ### Three-step generating chain lifting in $V^\delta \rtimes K$ -/

section ThreeStepLift

open Group Module

private lemma two_le_finrank_or_two_lt_card_gEnd {K V : Type*} [Group K] [Nontrivial K]
    [AddCommGroup V] [DistribMulAction K V] [Finite V] [FaithfulSMul K V]
    (hV : IsIrreducibleGModule K V) :
    let _ := hV.gEndField
    let _ : Fintype (GEnd K V) := Fintype.ofFinite (GEnd K V)
    2 ≤ Module.finrank (GEnd K V) V ∨ 2 < Fintype.card (GEnd K V) := by
  classical
  dsimp only; let _ := hV.gEndField; let _ : Fintype (GEnd K V) := Fintype.ofFinite (GEnd K V)
  by_contra h; push Not at h; have := hV.1
  have hn1 : Module.finrank (GEnd K V) V = 1 := by
    have hpos : 0 < Module.finrank (GEnd K V) V := Module.finrank_pos; omega
  have hF2 : Fintype.card (GEnd K V) = 2 := by
    have hgt : 1 < Fintype.card (GEnd K V) := Fintype.one_lt_card; omega
  have hV2 : Nat.card V = 2 := by
    rw [hV.natCard_eq_pow_finrank, hn1, pow_one, Nat.card_eq_fintype_card, hF2]
  obtain ⟨k, hk1⟩ := exists_ne (1 : K)
  obtain ⟨v, hv⟩ : ∃ v : V, k • v ≠ v := by
    by_contra hall; push Not at hall
    exact hk1 (eq_of_smul_eq_smul fun v ↦ by rw [one_smul]; exact hall v)
  have hv0 : v ≠ 0 := fun h0 ↦ hv (by simp [h0])
  have hkv0 : k • v ≠ 0 := fun h0 ↦ hv0 (by have := congrArg (k⁻¹ • ·) h0; simpa using this)
  cases nonempty_fintype V
  have hcard3 : ({(0 : V), v, k • v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv0.symm, hkv0.symm]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hv]), Finset.card_singleton]
  have hle : 3 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← hcard3]; exact Finset.card_le_univ _
  omega

private lemma exists_matrix_extension_rank_eq {K V : Type*} [Group K] [Finite K] [Nontrivial K]
    [Group.IsSolvable K] [AddCommGroup V] [DistribMulAction K V] [Finite V] [FaithfulSMul K V]
    (hV : IsIrreducibleGModule K V) {n δ : ℕ} (hδ : δ ≤ n) (b : Basis (Fin n) (GEnd K V) V)
    {x : K} {w : Fin δ → V}
    (hw : ∃ y : SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ),
      Subgroup.closure ({⟨Multiplicative.ofAdd w, x⟩, y} :
        Set (SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ))) = ⊤) :
    let _ := hV.gEndField
    ∃ B : Matrix (Fin n) (Fin n) (GEnd K V),
      (Matrix.fromRows (1 - gActionMatrix b x) B).rank = n ∧
      ∀ j : Fin δ, ∀ c : Fin n, B (Fin.castLE hδ j) c = b.repr (w j) c := by
  dsimp only; let _ := hV.gEndField
  obtain ⟨y, hy⟩ := hw
  let z := y.right; let v := y.left.toAdd
  let k : Fin 2 → K := ![x, z]; let w2 : Fin 2 → (Fin δ → V) := ![w, v]
  let Gδ := SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ)
  have hrange : (Set.range fun i : Fin 2 ↦ (⟨Multiplicative.ofAdd (w2 i), k i⟩ : Gδ)) =
      {⟨Multiplicative.ofAdd w, x⟩, y} := by
    ext g; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    constructor <;> rintro (rfl | rfl) <;>
      [exact Or.inl rfl; exact Or.inr (SemidirectProduct.ext (by simp [w2, v]) rfl);
       exact Or.inl rfl; exact Or.inr (SemidirectProduct.ext (by simp [w2, v]) rfl)]
  have hk : Subgroup.closure (Set.range k) = ⊤ := by
    have hmap : (Subgroup.closure ({⟨Multiplicative.ofAdd w, x⟩, y} : Set Gδ)).map
        SemidirectProduct.rightHom = ⊤ := by
      rw [hy, Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective]
    rwa [← hrange, MonoidHom.map_closure, ← Set.range_comp] at hmap
  have hiffM : Subgroup.closure (Set.range fun i : Fin 2 ↦
      (⟨Multiplicative.ofAdd (w2 i), k i⟩ : Gδ)) = ⊤ ↔
      (linearSemidirectMatrix b k w2).rank = n + δ :=
    closure_semidirect_eq_top_iff_rank_eq hV b hk w2
  let M : Matrix (Fin n ⊕ Fin δ) (Fin n ⊕ Fin n) (GEnd K V) :=
    (linearSemidirectMatrix b k w2).submatrix (Equiv.refl _) (finSumEquivFinTwoProd n)
  have hMli : LinearIndependent (GEnd K V) M.row :=
    (linearIndependent_iff_card_eq_finrank_span (R := GEnd K V) (b := M.row)).mpr
      (by rw [Set.finrank, ← M.rank_eq_finrank_span_row, Matrix.rank_submatrix,
        hiffM.mp (hrange.symm ▸ hy), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (Submodule.span (GEnd K V) (Set.range M.row))
  have hdimU : Module.finrank (GEnd K V) U = n - δ := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hU
    rw [finrank_span_eq_card hMli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hsum; omega
  let bU := (Module.finBasis (GEnd K V) U).reindex (finCongr hdimU)
  let eRow : Fin δ ⊕ Fin (n - δ) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hδ))
  let B : Matrix (Fin n) (Fin n) (GEnd K V) := Matrix.of fun i c ↦
    match eRow.symm i with
    | Sum.inl j => b.repr (w j) c
    | Sum.inr j => (bU j : Fin n ⊕ Fin n → GEnd K V) (Sum.inl c)
  let C : Matrix (Fin n) (Fin n) (GEnd K V) := Matrix.of fun i c ↦
    match eRow.symm i with
    | Sum.inl j => b.repr (v j) c
    | Sum.inr j => (bU j : Fin n ⊕ Fin n → GEnd K V) (Sum.inr c)
  let N := Matrix.fromBlocks (1 - gActionMatrix b x) (1 - gActionMatrix b z) B C
  have hNrow_top : ∀ r : Fin n, N.row (Sum.inl r) = M.row (Sum.inl r) := fun r ↦ by
    funext c; rcases c with c | c <;> simp [N, M, finSumEquivFinTwoProd, k]
  have hNrow_mid : ∀ j : Fin δ, N.row (Sum.inr (eRow (Sum.inl j))) = M.row (Sum.inr j) :=
    fun j ↦ by funext c; rcases c with c | c <;> simp [N, M, B, C, finSumEquivFinTwoProd, w2]
  have hNrow_bot : ∀ j : Fin (n - δ),
      N.row (Sum.inr (eRow (Sum.inr j))) = (bU j : Fin n ⊕ Fin n → GEnd K V) :=
    fun j ↦ by funext c; rcases c with c | c <;> simp [N, B, C]
  have hNrank : N.rank = Fintype.card (Fin n ⊕ Fin n) := by
    rw [rank_eq_card_rows_iff_forall_vecMul]; intro f hf
    let fM : Fin n ⊕ Fin δ → GEnd K V :=
      Sum.elim (fun r ↦ f (Sum.inl r)) (fun j ↦ f (Sum.inr (eRow (Sum.inl j))))
    let fU : Fin (n - δ) → GEnd K V := fun j ↦ f (Sum.inr (eRow (Sum.inr j)))
    have hsum0 : (∑ p : Fin n ⊕ Fin δ, fM p • M.row p) +
        (∑ j : Fin (n - δ), fU j • (bU j : Fin n ⊕ Fin n → GEnd K V)) = 0 := by
      funext c; have hfc := congrFun hf c
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply,
        ← Equiv.sum_comp eRow (fun i ↦ f (Sum.inr i) * N (Sum.inr i) c),
        Fintype.sum_sum_type] at hfc
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, fM, fU, Sum.elim_inl, Sum.elim_inr]
      rw [add_assoc, ← hfc]; congr 1
      · exact Finset.sum_congr rfl fun r _ ↦ by rw [← hNrow_top r]; rfl
      · congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [← hNrow_mid j]; rfl
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [← hNrow_bot j]; rfl
    obtain ⟨hfM0, hfU0⟩ := linearIndependent_pair_of_isCompl hMli
      (bU.linearIndependent.map' U.subtype U.ker_subtype) (fun j ↦ (bU j).2) hU hsum0
    funext p; rcases p with r | i
    · exact hfM0 (Sum.inl r)
    · rcases eRow.surjective i with ⟨j | j, rfl⟩
      · exact hfM0 (Sum.inr j)
      · exact hfU0 j
  have hNdet : IsUnit N.det := isUnit_iff_ne_zero.mpr ((det_ne_zero_iff_rank_eq_card' N).mpr hNrank)
  refine ⟨B, ?_, fun j c ↦ ?_⟩
  · simpa [Fintype.card_fin] using Matrix.rank_fromRows_left_of_isUnit_det_fromBlocks hNdet
  · rw [← show eRow (Sum.inl j) = Fin.castLE hδ j by ext; simp [eRow]]; simp [B]

/-- **Three-step generating chain lifting in $V^\delta \rtimes K$**: let `K` be finite,
nontrivial, and solvable, acting faithfully and irreducibly on finite `V`, and let
$\delta \le \dim_{\mathrm{End}_K(V)} V$. Given a 3-step generating chain $x_0, x_1, x_2, x_3 \in K$
and lifts $\langle w_0, x_0 \rangle$, $\langle w_3, x_3 \rangle$ in $V^\delta \rtimes K$ admitting
generating partners, there exist $w_1, w_2 : \mathrm{Fin}\,\delta \to V$ lifting the chain to
$V^\delta \rtimes K$. -/
theorem Group.exists_semidirect_generating_chain
    {K V : Type*} [Group K] [Finite K] [Nontrivial K] [Group.IsSolvable K]
    [AddCommGroup V] [DistribMulAction K V] [Finite V] [FaithfulSMul K V]
    (hV : IsIrreducibleGModule K V) {δ : ℕ} (hδ : δ ≤ Module.finrank (GEnd K V) V)
    {x₀ x₁ x₂ x₃ : K}
    (h₀₁ : Subgroup.closure ({x₀, x₁} : Set K) = ⊤)
    (h₁₂ : Subgroup.closure ({x₁, x₂} : Set K) = ⊤)
    (h₂₃ : Subgroup.closure ({x₂, x₃} : Set K) = ⊤)
    {w₀ w₃ : Fin δ → V}
    (hw₀ : ∃ y₀ : SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ),
      Subgroup.closure ({⟨Multiplicative.ofAdd w₀, x₀⟩, y₀} :
        Set (SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ))) = ⊤)
    (hw₃ : ∃ y₃ : SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ),
      Subgroup.closure ({⟨Multiplicative.ofAdd w₃, x₃⟩, y₃} :
        Set (SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ))) = ⊤) :
    ∃ w₁ w₂ : Fin δ → V,
      Subgroup.closure
        ({⟨Multiplicative.ofAdd w₀, x₀⟩, ⟨Multiplicative.ofAdd w₁, x₁⟩} :
          Set (SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ))) = ⊤ ∧
      Subgroup.closure
        ({⟨Multiplicative.ofAdd w₁, x₁⟩, ⟨Multiplicative.ofAdd w₂, x₂⟩} :
          Set (SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ))) = ⊤ ∧
      Subgroup.closure
        ({⟨Multiplicative.ofAdd w₂, x₂⟩, ⟨Multiplicative.ofAdd w₃, x₃⟩} :
          Set (SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ))) = ⊤ := by
  let _ := hV.gEndField; let _ : Fintype (GEnd K V) := Fintype.ofFinite (GEnd K V)
  let n := Module.finrank (GEnd K V) V; let b : Basis (Fin n) (GEnd K V) V := Module.finBasis _ V
  let A : K → Matrix (Fin n) (Fin n) (GEnd K V) := fun k ↦ 1 - gActionMatrix b k
  have hrow : ∀ {a c : K}, Subgroup.closure ({a, c} : Set K) = ⊤ →
      (Matrix.fromCols (A a) (A c)).rank = Fintype.card (Fin n) := fun {a c} hac ↦ by
    let k : Fin 2 → K := ![a, c]
    have hrk : Set.range k = ({a, c} : Set K) := by ext g; simp [k, eq_comm]; tauto
    have hsub : (Matrix.of fun (i : Fin n) (p : Fin 2 × Fin n) ↦
        (1 - gActionMatrix b (k p.1)) i p.2).submatrix (Equiv.refl _) (finSumEquivFinTwoProd n) =
        Matrix.fromCols (A a) (A c) := by
      ext i (j | j) <;> simp [A, k, finSumEquivFinTwoProd]
    rw [← hsub, Matrix.rank_submatrix, Fintype.card_fin]
    exact rank_one_sub_gActionMatrix_eq hV b (hrk.symm ▸ hac)
  obtain ⟨B₀, hcol₀, hB₀_eq⟩ := exists_matrix_extension_rank_eq hV hδ b hw₀
  obtain ⟨B₃, hcol₃, hB₃_eq⟩ := exists_matrix_extension_rank_eq hV hδ b hw₃
  have hcard : 2 ≤ Fintype.card (Fin n) ∨ 2 < Fintype.card (GEnd K V) := by
    simpa [Fintype.card_fin] using two_le_finrank_or_two_lt_card_gEnd hV
  obtain ⟨B₁, B₂, hdet₀₁, hdet₁₂, hdet₂₃⟩ := Matrix.exists_det_ne_zero_fromBlocks_chain
    (A x₀) (A x₁) (A x₂) (A x₃) B₀ B₃ hcard (hrow h₀₁) (hrow h₁₂) (hrow h₂₃)
    (by simpa [Fintype.card_fin] using hcol₀) (by simpa [Fintype.card_fin] using hcol₃)
  let toVec : Matrix (Fin n) (Fin n) (GEnd K V) → (Fin n → V) :=
    fun B j ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm (B j))
  have htoVec_repr : ∀ (B : Matrix (Fin n) (Fin n) (GEnd K V)),
      Matrix.of (fun j c ↦ b.repr (toVec B j) c) = B := fun B ↦ by ext j c; simp [toVec]
  let Gn := SemidirectProduct (Multiplicative (Fin n → V)) K (diagActionAut K V n)
  let Gδ := SemidirectProduct (Multiplicative (Fin δ → V)) K (diagActionAut K V δ)
  have hgen : ∀ {a c : K} {P Q : Matrix (Fin n) (Fin n) (GEnd K V)},
      Subgroup.closure ({a, c} : Set K) = ⊤ → (Matrix.fromBlocks (A a) (A c) P Q).det ≠ 0 →
      Subgroup.closure ({⟨Multiplicative.ofAdd (toVec P), a⟩,
        ⟨Multiplicative.ofAdd (toVec Q), c⟩} : Set Gn) = ⊤ := fun {a c P Q} hac hdet ↦ by
    have hiff : Subgroup.closure ({⟨Multiplicative.ofAdd (toVec P), a⟩,
        ⟨Multiplicative.ofAdd (toVec Q), c⟩} : Set Gn) = ⊤ ↔
        (Matrix.fromBlocks (A a) (A c) (Matrix.of fun j c ↦ b.repr (toVec P j) c)
          (Matrix.of fun j c ↦ b.repr (toVec Q j) c)).det ≠ 0 :=
      closure_pair_semidirect_eq_top_iff_det_ne_zero hV b hac _ _
    exact hiff.mpr (by simpa [htoVec_repr] using hdet)
  let π : Gn →* Gδ :=
    { toFun := fun g ↦ ⟨Multiplicative.ofAdd fun j ↦ g.left.toAdd (Fin.castLE hδ j), g.right⟩
      map_one' := SemidirectProduct.ext (by ext j; rfl) rfl
      map_mul' := fun a b ↦ SemidirectProduct.ext (by ext j; rfl) rfl }
  have hπ_surj : Function.Surjective π := fun g ↦
    ⟨⟨Multiplicative.ofAdd fun i ↦ if hi : i.1 < δ then g.left.toAdd ⟨i.1, hi⟩ else 0, g.right⟩,
      SemidirectProduct.ext (by ext j; simp [π]) rfl⟩
  have hmap_pair : ∀ {a c : Gn}, Subgroup.closure ({a, c} : Set Gn) = ⊤ →
      Subgroup.closure ({π a, π c} : Set Gδ) = ⊤ := fun {a c} h ↦ by
    rw [← Set.image_pair, ← MonoidHom.map_closure, h, Subgroup.map_top_of_surjective π hπ_surj]
  let w₁ : Fin δ → V := fun j ↦ toVec B₁ (Fin.castLE hδ j)
  let w₂ : Fin δ → V := fun j ↦ toVec B₂ (Fin.castLE hδ j)
  have hπ₀ : π ⟨Multiplicative.ofAdd (toVec B₀), x₀⟩ = ⟨Multiplicative.ofAdd w₀, x₀⟩ :=
    SemidirectProduct.ext (congrArg Multiplicative.ofAdd (funext fun j ↦ b.repr.injective
      (by ext c; simp [toVec, hB₀_eq j c]))) rfl
  have hπ₁ : π ⟨Multiplicative.ofAdd (toVec B₁), x₁⟩ = ⟨Multiplicative.ofAdd w₁, x₁⟩ := rfl
  have hπ₂ : π ⟨Multiplicative.ofAdd (toVec B₂), x₂⟩ = ⟨Multiplicative.ofAdd w₂, x₂⟩ := rfl
  have hπ₃ : π ⟨Multiplicative.ofAdd (toVec B₃), x₃⟩ = ⟨Multiplicative.ofAdd w₃, x₃⟩ :=
    SemidirectProduct.ext (congrArg Multiplicative.ofAdd (funext fun j ↦ b.repr.injective
      (by ext c; simp [toVec, hB₃_eq j c]))) rfl
  have h01 := hmap_pair (hgen h₀₁ hdet₀₁); rw [hπ₀, hπ₁] at h01
  have h12 := hmap_pair (hgen h₁₂ hdet₁₂); rw [hπ₁, hπ₂] at h12
  have h23 := hmap_pair (hgen h₂₃ hdet₂₃); rw [hπ₂, hπ₃] at h23
  exact ⟨w₁, w₂, h01, h12, h23⟩

end ThreeStepLift

/-! ### Sharpness witnesses at `K = PUnit` and concrete witness on `GL (Fin 2) (ZMod 2)` -/

section Witnesses

open Group Module

private lemma faithful_and_irreducible_punit_zmod_two :
    FaithfulSMul PUnit.{1} (ZMod 2) ∧ IsIrreducibleGModule PUnit.{1} (ZMod 2) := by
  refine ⟨⟨fun _ ↦ Subsingleton.elim _ _⟩, inferInstance, fun W _ ↦ ?_⟩
  by_cases h1 : (1 : ZMod 2) ∈ W
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    fin_cases x
    · exact W.zero_mem
    · exact h1
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
    fin_cases x
    · rfl
    · exact (h1 hx).elim

/-- Sharpness witness for `[Nontrivial K]` in `Group.rank_one_sub_gActionMatrix_eq`: for the
trivial group `PUnit` acting faithfully and irreducibly on `ZMod 2` ($\dim = 1$), the matrix
$(1 - X_{k_1} \;\; \cdots \;\; 1 - X_{k_d})$ has rank $0 \ne 1$. -/
theorem Group.rank_one_sub_gActionMatrix_punit_eq_zero (d : ℕ) :
    FaithfulSMul PUnit.{1} (ZMod 2) ∧
      ∃ (hV : IsIrreducibleGModule PUnit.{1} (ZMod 2))
        (b : Basis (Fin 1) (GEnd PUnit.{1} (ZMod 2)) (ZMod 2)),
        let _ := hV.gEndField
        Subgroup.closure (Set.range (fun _ : Fin d ↦ PUnit.unit)) = ⊤ ∧
        Matrix.rank (Matrix.of fun (i : Fin 1) (p : Fin d × Fin 1) ↦
          (1 - gActionMatrix b (PUnit.unit)) i p.2) = 0 := by
  obtain ⟨hF, hV⟩ := faithful_and_irreducible_punit_zmod_two
  let _ := hV.gEndField
  have hfr : Module.finrank (GEnd PUnit.{1} (ZMod 2)) (ZMod 2) = 1 :=
    (hV.finrank_eq_one_and_natCard_gEnd_eq_of_comm fun _ _ _ ↦ rfl).1
  let b : Basis (Fin 1) (GEnd PUnit.{1} (ZMod 2)) (ZMod 2) :=
    (Module.finBasis _ (ZMod 2)).reindex (finCongr hfr)
  refine ⟨hF, hV, b, eq_top_iff.mpr fun x _ ↦ by cases x; exact Subgroup.one_mem _, ?_⟩
  have hzero : (Matrix.of fun (i : Fin 1) (p : Fin d × Fin 1) ↦
      (1 - gActionMatrix b (PUnit.unit)) i p.2) = 0 := by
    ext i ⟨j, c⟩; have h1 : gActionMatrix b (PUnit.unit : PUnit.{1}) = 1 := gActionMatrix_one b
    simp [h1]
  rw [hzero, Matrix.rank_zero]

/-- Sharpness witness for `[Nontrivial K]` in `Group.isDGenerated_semidirect_iff`: for `PUnit`
acting faithfully and irreducibly on `ZMod 2` ($\dim = 1$), $(\mathbb{Z}/2\mathbb{Z})^1 \rtimes
\mathrm{PUnit}$ is $1$-generated even though $1 > 1 \cdot (1 - 1)$. -/
theorem Group.isDGenerated_semidirect_punit_zmod_two :
    FaithfulSMul PUnit.{1} (ZMod 2) ∧ IsIrreducibleGModule PUnit.{1} (ZMod 2) ∧
      Module.finrank (GEnd PUnit.{1} (ZMod 2)) (ZMod 2) = 1 ∧
      IsDGenerated (SemidirectProduct (Multiplicative (Fin 1 → ZMod 2)) PUnit.{1}
        (diagActionAut PUnit.{1} (ZMod 2) 1)) 1 := by
  obtain ⟨hF, hV⟩ := faithful_and_irreducible_punit_zmod_two
  have hfr : Module.finrank (GEnd PUnit.{1} (ZMod 2)) (ZMod 2) = 1 :=
    (hV.finrank_eq_one_and_natCard_gEnd_eq_of_comm fun _ _ _ ↦ rfl).1
  refine ⟨hF, hV, hfr, isDGenerated_iff_exists_fin_range.mpr
    ⟨fun _ ↦ ⟨Multiplicative.ofAdd fun _ ↦ (1 : ZMod 2), PUnit.unit⟩, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx0 : x.left.toAdd 0 = 0 ∨ x.left.toAdd 0 = 1 := by
    rcases x.left.toAdd 0 with ⟨val, hval⟩; interval_cases val <;> [left; right] <;> rfl
  rcases hx0 with h0 | h1
  · rw [show x = 1 from SemidirectProduct.ext (by ext i; fin_cases i; exact h0) rfl]
    exact Subgroup.one_mem _
  · rw [show x = ⟨Multiplicative.ofAdd fun _ ↦ (1 : ZMod 2), PUnit.unit⟩ from
      SemidirectProduct.ext (by ext i; fin_cases i; exact h1) rfl]
    exact Subgroup.subset_closure ⟨0, rfl⟩

private def glGenS : GL (Fin 2) (ZMod 2) :=
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  ⟨M, M, by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private def glGenT : GL (Fin 2) (ZMod 2) :=
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  let Minv : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  ⟨M, Minv, by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private lemma permFinThree_closure_eq_top :
    Subgroup.closure ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 1 * Equiv.swap 0 2} :
      Set (Equiv.Perm (Fin 3))) = ⊤ := by
  let S := Subgroup.closure ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 1 * Equiv.swap 0 2} :
    Set (Equiv.Perm (Fin 3)))
  have hs : Equiv.swap (0 : Fin 3) 1 ∈ S := Subgroup.subset_closure (by simp)
  have ht : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 ∈ S := Subgroup.subset_closure (by simp)
  have huniv : ({(1 : Equiv.Perm (Fin 3)), Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 0 2,
      (Equiv.swap 0 1 * Equiv.swap 0 2) ^ 2, Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 0 2),
      Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 0 2) ^ 2} :
      Finset (Equiv.Perm (Fin 3))) = Finset.univ := by decide
  rw [eq_top_iff]; intro σ _
  have hσ := huniv.symm ▸ Finset.mem_univ σ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact S.one_mem
  · exact hs
  · exact ht
  · exact S.pow_mem ht 2
  · exact S.mul_mem hs ht
  · exact S.mul_mem hs (S.pow_mem ht 2)

private lemma glFinTwoZModTwo_mulEquiv_perm_fin_three :
    Nonempty (GL (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3)) := by
  let nz : Fin 3 ≃ {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨![1, 0], by decide⟩ | 1 => ⟨![0, 1], by decide⟩ | 2 => ⟨![1, 1], by decide⟩
      invFun := fun v ↦ if v.1 0 = 1 then (if v.1 1 = 0 then 0 else 2) else 1
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := by decide }
  let act : GL (Fin 2) (ZMod 2) →* Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    { toFun := fun g ↦
        { toFun := fun v ↦ ⟨g.val *ᵥ v.1, fun h0 ↦ v.2 <| by
            have := congrArg (g.inv *ᵥ ·) h0
            rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
            exact this⟩
          invFun := fun v ↦ ⟨g.inv *ᵥ v.1, fun h0 ↦ v.2 <| by
            have := congrArg (g.val *ᵥ ·) h0
            rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
            exact this⟩
          left_inv := fun v ↦ Subtype.ext <| by simp [Matrix.mulVec_mulVec]
          right_inv := fun v ↦ Subtype.ext <| by simp [Matrix.mulVec_mulVec] }
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [Matrix.mulVec_mulVec] }
  let φ : GL (Fin 2) (ZMod 2) →* Equiv.Perm (Fin 3) :=
    { toFun := fun g ↦ nz.symm.permCongr (act g)
      map_one' := by ext i; simp [Equiv.permCongr_apply]
      map_mul' := fun g₁ g₂ ↦ by ext i; simp [Equiv.permCongr_apply] }
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦ by
    apply Units.ext; ext i j
    have hact : act g₁ = act g₂ := nz.symm.permCongr.injective h
    have hv : ∀ v : Fin 2 → ZMod 2, g₁.val *ᵥ v = g₂.val *ᵥ v := fun v ↦ by
      by_cases hv0 : v = 0; · simp [hv0]
      · exact congrArg Subtype.val (Equiv.Perm.congr_fun hact ⟨v, hv0⟩)
    simpa [Matrix.mulVec_single] using congrFun (hv (Pi.single j 1)) i
  have hφ_surj : Function.Surjective φ := by
    have hst : φ glGenS = Equiv.swap 0 1 := by ext i; fin_cases i <;> decide
    have htt : φ glGenT = Equiv.swap 0 1 * Equiv.swap 0 2 := by ext i; fin_cases i <;> decide
    have hrange : φ.range = ⊤ := eq_top_iff.mpr <| permFinThree_closure_eq_top ▸
      (Subgroup.closure_le φ.range).mpr (Set.pair_subset ⟨glGenS, hst⟩ ⟨glGenT, htt⟩)
    exact fun σ ↦ MonoidHom.mem_range.mp (hrange.symm ▸ Subgroup.mem_top σ)
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

/-- Concrete `[Nontrivial]` witness on $\mathrm{GL}_2(\mathbb{F}_2)$ acting on $\mathbb{F}_2^2$:
the action is faithful and irreducible with $|\mathrm{End}_K(V)| = 2$ and $\dim_F V = 2$,
$\mathrm{GL}_2(\mathbb{F}_2)$ is solvable and $2$-generated,
$V^2 \rtimes \mathrm{GL}_2(\mathbb{F}_2)$ is $2$-generated, and
$V^3 \rtimes \mathrm{GL}_2(\mathbb{F}_2)$ is not $2$-generated. -/
theorem Group.linearSemidirect_witness_gl_fin_two_zmod_two :
    let _ : DistribMulAction (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) :=
      { smul := fun g v ↦ g.val *ᵥ v
        one_smul := Matrix.one_mulVec
        mul_smul := fun g₁ g₂ v ↦ (Matrix.mulVec_mulVec v g₁.val g₂.val).symm
        smul_zero := fun g ↦ Matrix.mulVec_zero g.val
        smul_add := fun g ↦ Matrix.mulVec_add g.val }
    Nontrivial (GL (Fin 2) (ZMod 2)) ∧ Group.IsSolvable (GL (Fin 2) (ZMod 2)) ∧
      FaithfulSMul (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) ∧
      IsIrreducibleGModule (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) ∧
      Nat.card (GEnd (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2)) = 2 ∧
      Module.finrank (GEnd (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2)) (Fin 2 → ZMod 2) = 2 ∧
      IsDGenerated (SemidirectProduct (Multiplicative (Fin 2 → (Fin 2 → ZMod 2)))
        (GL (Fin 2) (ZMod 2)) (diagActionAut (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) 2)) 2 ∧
      ¬ IsDGenerated (SemidirectProduct (Multiplicative (Fin 3 → (Fin 2 → ZMod 2)))
        (GL (Fin 2) (ZMod 2)) (diagActionAut (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) 3)) 2 := by
  intro _
  let K₂ := GL (Fin 2) (ZMod 2); let V₂ := Fin 2 → ZMod 2
  obtain ⟨e⟩ := glFinTwoZModTwo_mulEquiv_perm_fin_three
  have hnt : Nontrivial K₂ := ⟨⟨glGenS, 1, fun h ↦ by
    have h01 : glGenS.val 0 1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 := by rw [h]; rfl
    revert h01; decide⟩⟩
  have hS3_solv : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    Subgroup.solvableRadical_eq_top_iff.mp Subgroup.solvableRadical_perm_fin_three
  have hsolv : Group.IsSolvable K₂ :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hfaith : FaithfulSMul K₂ V₂ := ⟨fun {g₁ g₂} h ↦ Units.ext <| Matrix.ext fun i j ↦ by
    have hij : (g₁.val *ᵥ Pi.single j 1) i = (g₂.val *ᵥ Pi.single j 1) i :=
      congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using hij⟩
  have hT_10 : glGenT • (![1, 0] : V₂) = ![1, 1] := by ext i; fin_cases i <;> decide
  have hT_11 : glGenT • (![1, 1] : V₂) = ![0, 1] := by ext i; fin_cases i <;> decide
  have hT_01 : glGenT • (![0, 1] : V₂) = ![1, 0] := by ext i; fin_cases i <;> decide
  have hV_cases : ∀ v : V₂, v = 0 ∨ v = ![1, 0] ∨ v = ![1, 1] ∨ v = ![0, 1] := by decide
  have hirr : IsIrreducibleGModule K₂ V₂ := by
    refine ⟨inferInstance, fun W hW ↦ ?_⟩
    by_cases hbot : W = ⊥; · exact Or.inl hbot
    refine Or.inr (eq_top_iff.mpr fun v _ ↦ ?_)
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra hall; push Not at hall; exact hbot (eq_bot_iff.mpr hall)
    have hall : (![1, 0] : V₂) ∈ W ∧ (![1, 1] : V₂) ∈ W ∧ (![0, 1] : V₂) ∈ W := by
      rcases hV_cases w with rfl | rfl | rfl | rfl
      · exact (hw0 rfl).elim
      · have h11 := hT_10 ▸ hW glGenT _ hwW; exact ⟨hwW, h11, hT_11 ▸ hW glGenT _ h11⟩
      · have h01 := hT_11 ▸ hW glGenT _ hwW; exact ⟨hT_01 ▸ hW glGenT _ h01, hwW, h01⟩
      · have h10 := hT_01 ▸ hW glGenT _ hwW; exact ⟨h10, hT_10 ▸ hW glGenT _ h10, hwW⟩
    rcases hV_cases v with rfl | rfl | rfl | rfl
    · exact W.zero_mem
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  let _ := hirr.gEndField
  have hpow := hirr.natCard_eq_pow_finrank
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hpow
  have hfr_ne1 : Module.finrank (GEnd K₂ V₂) V₂ ≠ 1 := fun h1 ↦ by
    let b1 := (Module.finBasis (GEnd K₂ V₂) V₂).reindex (finCongr h1)
    have hcomm : glGenS • (glGenT • b1 0) = glGenT • (glGenS • b1 0) := by
      have hS := b1.sum_repr (glGenS • b1 0); have hT := b1.sum_repr (glGenT • b1 0)
      rw [Fin.sum_univ_one] at hS hT
      conv_lhs => rw [← hT, ← GEnd.smul_comm, ← hS, smul_smul]
      conv_rhs => rw [← hS, ← GEnd.smul_comm, ← hT, smul_smul, mul_comm]
    have hST_eq : glGenS * glGenT = glGenT * glGenS := eq_of_smul_eq_smul fun v ↦ by
      have hv := b1.sum_repr v; rw [Fin.sum_univ_one] at hv
      rw [← hv, ← GEnd.smul_comm, ← GEnd.smul_comm, mul_smul, mul_smul, hcomm]
    have h01 : (glGenS * glGenT).val 0 1 = (glGenT * glGenS).val 0 1 := by rw [hST_eq]
    revert h01; decide
  have hq_ge : 2 ≤ Nat.card (GEnd K₂ V₂) := Finite.one_lt_card
  have hfr_pos : 0 < Module.finrank (GEnd K₂ V₂) V₂ := Module.finrank_pos
  have hfr2 : Module.finrank (GEnd K₂ V₂) V₂ = 2 := by
    by_contra hne2; have hge3 : 3 ≤ Module.finrank (GEnd K₂ V₂) V₂ := by omega
    have h8 : 8 ≤ 4 := calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ Nat.card (GEnd K₂ V₂) ^ 3 := Nat.pow_le_pow_left hq_ge 3
      _ ≤ Nat.card (GEnd K₂ V₂) ^ Module.finrank (GEnd K₂ V₂) V₂ :=
          Nat.pow_le_pow_right (by omega) hge3
      _ = 4 := hpow.symm
    omega
  have hcardF : Nat.card (GEnd K₂ V₂) = 2 := by rw [hfr2] at hpow; nlinarith
  have h2genK : IsDGenerated K₂ 2 := isDGenerated_two_of_closure_pair <| by
    have hpair : Subgroup.closure ({e.symm (Equiv.swap 0 1),
        e.symm (Equiv.swap 0 1 * Equiv.swap 0 2)} : Set K₂) = ⊤ := by
      rw [← Set.image_pair, show e.symm '' _ = e.symm.toMonoidHom '' _ from rfl,
        ← MonoidHom.map_closure, permFinThree_closure_eq_top,
        Subgroup.map_top_of_surjective _ e.symm.surjective]
    exact hpair
  have hgen2 : IsDGenerated (SemidirectProduct (Multiplicative (Fin 2 → V₂)) K₂
      (diagActionAut K₂ V₂ 2)) 2 :=
    (isDGenerated_semidirect_iff hirr h2genK (by omega)).mpr (by rw [hfr2])
  have hgen3 : ¬ IsDGenerated (SemidirectProduct (Multiplicative (Fin 3 → V₂)) K₂
      (diagActionAut K₂ V₂ 3)) 2 := by
    rw [isDGenerated_semidirect_iff hirr h2genK (by omega), hfr2]; decide
  exact ⟨hnt, hsolv, hfaith, hirr, hcardF, hfr2, hgen2, hgen3⟩

end Witnesses
