module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.PowerGraph

/-!
# Inductive Descent Proof of Trofimov's Vertex-Transitive Polynomial Growth Theorem

Under standard Lean axioms, induction on the weakly polynomial volume-growth exponent `d : ℕ`
proving
`SimpleGraph.trofimov_polynomialGrowth_proof`:

* Base case `d = 0`: weakly polynomial volume growth of degree `0` forces `V` to be finite, where
  `K = ⊤` satisfies all conclusions trivially.
* Inductive step `d → d + 1` (for infinite `V`):
  1. `SimpleGraph.exists_normal_finiteIndex_surj_int` extracts a normal finite-index subgroup
     `H₀ ◁ H` and a surjective homomorphism `ψ : H₀ →* Multiplicative ℤ` vanishing on
     `H₀ ∩ stabilizer H x₀`.
  2. `SimpleGraph.exists_connected_orbitPowGraph_ker` and
     `SimpleGraph.hasWeaklyPolynomialVolumeGrowth_ker_degree_drop` descend to a connected orbit
     power graph `G_N` on `V_N = ker(ψ) • x₀` of weakly polynomial growth degree `d`.
  3. The induction hypothesis yields a normal finite-orbit subgroup `K_N ◁ N := ker(ψ)` with
     finitely generated virtually nilpotent quotient `N ⧸ K_N`, upgraded by
     `exists_maximal_normal_finite_orbit_subgroup` to a maximal `H₀`-normal finite-orbit subgroup
     `K_max ◁ H₀` with `K_N ≤ K_max ≤ N`.
  4. On the connected finite-index orbit power graph `G₀` on `V₀ = H₀ • x₀`, the kernel of the
     induced action lies inside `K_max`, transferring weakly polynomial growth to `H₀ ⧸ K_max`.
     Applying `isVirtuallyNilpotent_of_normal_virtuallyNilpotent_cyclicQuotient` to the cyclic
     extension `1 → N / K_max → H₀ / K_max → ℤ → 1` proves `H₀ ⧸ K_max` is virtually nilpotent.
  5. Passing to the normal core `K := (K_max.map H₀.subtype).normalCore ◁ H` preserves finite
     orbits, virtual nilpotency of `H ⧸ K`, and finiteness of stabilizer images in `H ⧸ K`.
  6. `SimpleGraph.hasVirtuallyNilpotentQuotient_of_finite_orbit_and_stabilizer_image` upgrades the
     inductive conclusion to `G.HasVirtuallyNilpotentQuotient H`.
-/

@[expose] public section

open Set Finset BigOperators
open scoped Pointwise

namespace SimpleGraph

section TrofimovDescent

/-- Strengthened inductive predicate at weakly polynomial volume-growth exponent `d : ℕ`. -/
private def TrofimovStrong.{u} (d : ℕ) : Prop :=
  ∀ {V : Type u} [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite],
    G.Connected → ∀ {H : Subgroup (G ≃g G)}, MulAction.IsPretransitive H V →
      (∃ (C : ℝ), 0 < C ∧ ∃ (u : ℕ → ℕ), StrictMono u ∧ 1 ≤ u 0 ∧
        ∀ (x : V) (k : ℕ), (G.vertexMetricBall (u k) x).Finite ∧
          ((G.vertexMetricBall (u k) x).ncard : ℝ) ≤ C * (u k : ℝ) ^ d) →
      ∃ (K : Subgroup H) (_ : K.Normal),
        (∀ x : V, (MulAction.orbit K x).Finite) ∧
        Group.IsVirtuallyNilpotent (H ⧸ K) ∧
        (∀ x : V, ((QuotientGroup.mk' K) '' (MulAction.stabilizer H x : Set H)).Finite)

/-- Trivial witness `K = ⊤` when the vertex type `V` is finite. -/
private lemma trofimovStrong_of_finite.{u} {V : Type u} [Finite V] {G : SimpleGraph V}
    {H : Subgroup (G ≃g G)} :
    ∃ (K : Subgroup H) (_ : K.Normal),
      (∀ x : V, (MulAction.orbit K x).Finite) ∧
      Group.IsVirtuallyNilpotent (H ⧸ K) ∧
      (∀ x : V, ((QuotientGroup.mk' K) '' (MulAction.stabilizer H x : Set H)).Finite) := by
  have hsub : Subsingleton (H ⧸ (⊤ : Subgroup H)) :=
    ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      exact QuotientGroup.eq.mpr trivial⟩
  have hfinQ : Finite (H ⧸ (⊤ : Subgroup H)) := Finite.of_subsingleton
  exact ⟨⊤, inferInstance, fun _ ↦ Set.toFinite _, Group.isVirtuallyNilpotent_of_finite,
    fun _ ↦ Set.toFinite _⟩

/-- Base case `d = 0`: bounded metric balls force `V` to be finite. -/
private lemma trofimovStrong_zero.{u} : TrofimovStrong.{u} 0 := by
  intro V _ G _ hconn H hpre ⟨C, hC, u, hu_mono, _, hbound⟩
  rcases finite_or_infinite V with hfin | hinf
  · exact trofimovStrong_of_finite
  · exfalso
    have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
    obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
    let x₀ : V := Classical.arbitrary V
    let k : ℕ := Nat.ceil C + 1
    have huk_ge : k ≤ u k := hu_mono.id_le k
    have hcard_ge : u k + 1 ≤ (ballFinset hΔ (u k) x₀).card :=
      card_ballFinset_ge_succ_of_infinite hΔ hconn x₀ (u k)
    have hncard_ge : (k + 1 : ℕ) ≤ (G.vertexMetricBall (u k) x₀).ncard := by
      rw [← card_ballFinset hΔ (u k) x₀]
      omega
    have hreal_ge : ((k : ℝ) + 1) ≤ ((G.vertexMetricBall (u k) x₀).ncard : ℝ) := by
      exact_mod_cast hncard_ge
    have hreal_le : ((G.vertexMetricBall (u k) x₀).ncard : ℝ) ≤ C := by
      simpa using (hbound x₀ k).2
    have hC_le : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have hk_eq : (k : ℝ) = (Nat.ceil C : ℝ) + 1 := by dsimp only [k]; push_cast; rfl
    linarith

/-- Passing from an `H₀`-normal finite-orbit subgroup `K_max ◁ H₀` (with `H₀ ◁ H` finite-index,
`H₀ ⧸ K_max` virtually nilpotent, and finite stabilizer image at `x₀`) to its normal core
`K := (K_max.map H₀.subtype).normalCore ◁ H`. -/
private lemma normalCore_descent_step.{u} {V : Type u} {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (x₀ : V)
    (H₀ : Subgroup H) [hH₀_norm : H₀.Normal] [hH₀_fi : H₀.FiniteIndex]
    (K_max : Subgroup H₀) [hK_max_norm : K_max.Normal]
    (horb : ∀ x : V, (MulAction.orbit K_max x).Finite)
    (hvn : Group.IsVirtuallyNilpotent (H₀ ⧸ K_max))
    (hstab :
      ((QuotientGroup.mk' K_max) '' ((MulAction.stabilizer H x₀).subgroupOf H₀ : Set H₀)).Finite) :
    ∃ (K : Subgroup H) (_ : K.Normal),
      (∀ x : V, (MulAction.orbit K x).Finite) ∧
      Group.IsVirtuallyNilpotent (H ⧸ K) ∧
      (∀ x : V, ((QuotientGroup.mk' K) '' (MulAction.stabilizer H x : Set H)).Finite) := by
  classical
  let M : Subgroup H := K_max.map H₀.subtype
  let K : Subgroup H := M.normalCore
  have hK_norm : K.Normal := M.normalCore_normal
  have hK_le_M : K ≤ M := M.normalCore_le
  have hM_le_H₀ : M ≤ H₀ := by rintro _ ⟨a, -, rfl⟩; exact a.2
  -- 1. Finite orbits of `K` on `V`.
  have hK_orb : ∀ x : V, (MulAction.orbit K x).Finite := fun x ↦ by
    refine (horb x).subset ?_
    rintro _ ⟨k, rfl⟩
    rcases hK_le_M k.2 with ⟨a, ha, haeq⟩
    exact ⟨⟨a, ha⟩, by change (H₀.subtype a) • x = k.1 • x; rw [haeq]⟩
  -- 2. Conjugation homomorphism `Φ : H₀ →* (∀ q : H ⧸ H₀, H₀ ⧸ K_max)` with `Φ.ker = K ∩ H₀`.
  have hfin_Q : Finite (H ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
  let π₀ : H₀ →* H₀ ⧸ K_max := QuotientGroup.mk' K_max
  let conjOut : (H ⧸ H₀) → (H₀ →* H₀) := fun q ↦
    { toFun := fun h ↦ ⟨(Quotient.out q)⁻¹ * h.1 * Quotient.out q,
        by simpa [inv_inv] using hH₀_norm.conj_mem h.1 h.2 (Quotient.out q)⁻¹⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  let Φ : H₀ →* (∀ _ : H ⧸ H₀, H₀ ⧸ K_max) := MonoidHom.pi fun q ↦ π₀.comp (conjOut q)
  have hΦ_ker : Φ.ker = K.subgroupOf H₀ := by
    ext h
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro hker b
      let q : H ⧸ H₀ := QuotientGroup.mk b⁻¹
      let r : H := Quotient.out q
      have hru : r⁻¹ * b⁻¹ ∈ H₀ := QuotientGroup.eq.mp (Quotient.out_eq q)
      let u : H₀ := ⟨r⁻¹ * b⁻¹, hru⟩
      have hq0 : π₀ (conjOut q h) = 1 := congrFun hker q
      have hconj_mem : conjOut q h ∈ K_max := (QuotientGroup.eq_one_iff _).mp hq0
      have hconj_u : u⁻¹ * conjOut q h * u ∈ K_max :=
        hK_max_norm.conj_mem (conjOut q h) hconj_mem u⁻¹
      refine ⟨u⁻¹ * conjOut q h * u, hconj_u, ?_⟩
      change (r⁻¹ * b⁻¹)⁻¹ * (r⁻¹ * h.1 * r) * (r⁻¹ * b⁻¹) = b * h.1 * b⁻¹
      group
    · intro hK
      funext q
      have hmemM : (Quotient.out q)⁻¹ * h.1 * ((Quotient.out q)⁻¹)⁻¹ ∈ M := hK (Quotient.out q)⁻¹
      rw [inv_inv] at hmemM
      rcases hmemM with ⟨a, ha, haeq⟩
      have heq : conjOut q h = a := Subtype.ext haeq.symm
      change π₀ (conjOut q h) = 1
      rw [heq]
      exact (QuotientGroup.eq_one_iff a).mpr ha
  -- 3. `H ⧸ K` is virtually nilpotent.
  have hΦ_range_vn : Group.IsVirtuallyNilpotent Φ.range := by
    have hpi_vn : Group.IsVirtuallyNilpotent (∀ _ : H ⧸ H₀, H₀ ⧸ K_max) :=
      Group.isVirtuallyNilpotent_pi fun _ ↦ hvn
    exact Group.isVirtuallyNilpotent_of_injective Φ.range.subtype Subtype.val_injective hpi_vn
  have hH₀K_vn : Group.IsVirtuallyNilpotent (H₀ ⧸ K.subgroupOf H₀) := by
    let e_hom : H₀ ⧸ K.subgroupOf H₀ →* Φ.range :=
      QuotientGroup.lift (K.subgroupOf H₀) Φ.rangeRestrict fun h hh ↦ by
        apply Subtype.ext
        exact MonoidHom.mem_ker.mp (hΦ_ker.symm ▸ hh)
    have he_inj : Function.Injective e_hom := fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      apply QuotientGroup.eq.mpr
      rw [← hΦ_ker, MonoidHom.mem_ker, map_mul, map_inv]
      exact inv_mul_eq_one.mpr (congrArg Subtype.val hab)
    exact Group.isVirtuallyNilpotent_of_injective e_hom he_inj hΦ_range_vn
  let πK : H →* H ⧸ K := QuotientGroup.mk' K
  let Q₀ : Subgroup (H ⧸ K) := H₀.map πK
  have hQ₀_fi : Q₀.FiniteIndex := by
    let surj : H ⧸ H₀ → (H ⧸ K) ⧸ Q₀ :=
      Quotient.lift (fun h : H ↦ QuotientGroup.mk (πK h)) fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ H₀ := QuotientGroup.leftRel_apply.mp hab
        apply QuotientGroup.eq.mpr
        rw [← map_inv, ← map_mul]
        exact ⟨a⁻¹ * b, hmem, rfl⟩
    have hsurj : Function.Surjective surj := fun y ↦ by
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk h, rfl⟩
    have : Finite ((H ⧸ K) ⧸ Q₀) := Finite.of_surjective surj hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hQ₀_vn : Group.IsVirtuallyNilpotent Q₀ := by
    let fQ : H₀ →* Q₀ :=
      { toFun := fun h ↦ ⟨πK h.1, ⟨h.1, h.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one πK)
        map_mul' := fun a b ↦ Subtype.ext (map_mul πK a.1 b.1) }
    let liftQ : H₀ ⧸ K.subgroupOf H₀ →* Q₀ :=
      QuotientGroup.lift (K.subgroupOf H₀) fQ fun h hh ↦
        Subtype.ext ((QuotientGroup.eq_one_iff h.1).mpr hh)
    have hliftQ_surj : Function.Surjective liftQ := by
      rintro ⟨_, ⟨h, hh, rfl⟩⟩
      exact ⟨QuotientGroup.mk ⟨h, hh⟩, Subtype.ext rfl⟩
    exact Group.isVirtuallyNilpotent_of_surjective liftQ hliftQ_surj hH₀K_vn
  have hHK_vn : Group.IsVirtuallyNilpotent (H ⧸ K) :=
    Group.isVirtuallyNilpotent_of_finiteIndex_subgroup Q₀ hQ₀_vn
  -- 4. Finite stabilizer images in `H ⧸ K`: first at `x₀`, then at all `x : V`.
  let St : Subgroup H := MulAction.stabilizer H x₀
  let V₀ : Set V := { v : V | ∃ h : H₀, h.1 • x₀ = v }
  choose rep₀ hrep₀ using fun v : V₀ ↦ v.2
  have hΦSt_coord_fin : ∀ q : H ⧸ H₀,
      ((fun s : H₀ ↦ Φ s q) '' (St.subgroupOf H₀ : Set H₀)).Finite := fun q ↦ by
    let r : H := Quotient.out q
    let d_r : ℕ := G.dist x₀ (r • x₀)
    let B_r : Set V₀ := Subtype.val ⁻¹' G.vertexMetricBall (2 * d_r) x₀
    have hBr_fin : B_r.Finite :=
      (hΔ.finite_vertexMetricBall (2 * d_r) x₀).preimage Subtype.val_injective.injOn
    let P : Set (V₀ × (H₀ ⧸ K_max)) := B_r ×ˢ (π₀ '' (St.subgroupOf H₀ : Set H₀))
    have hP_fin : P.Finite := hBr_fin.prod hstab
    refine (hP_fin.image fun p : V₀ × (H₀ ⧸ K_max) ↦ π₀ (rep₀ p.1) * p.2).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    let s' : H₀ := conjOut q s
    have hs_fix : s.1 • x₀ = x₀ := hs
    have hdist_s' : G.dist x₀ (s'.1 • x₀) ≤ 2 * d_r := by
      have h1 : G.dist x₀ (s'.1 • x₀) = G.dist (r • x₀) (s.1 • (r • x₀)) := by
        have hstep := (r.1.dist_eq x₀ (s'.1 • x₀)).symm
        have hact : r.1 (s'.1 • x₀) = s.1 • (r • x₀) := by
          change (r * (r⁻¹ * s.1 * r)) • x₀ = (s.1 * r) • x₀
          rw [show r * (r⁻¹ * s.1 * r) = s.1 * r by group]
        rw [hact] at hstep
        exact hstep
      have h2 : G.dist x₀ (s.1 • (r • x₀)) = d_r := by
        have hstep := s.1.1.dist_eq x₀ (r • x₀)
        change G.dist (s.1 • x₀) (s.1 • (r • x₀)) = G.dist x₀ (r • x₀) at hstep
        rw [hs_fix] at hstep
        exact hstep
      have htri := hconn.dist_triangle (u := r • x₀) (v := x₀) (w := s.1 • (r • x₀))
      rw [G.dist_comm (u := r • x₀) (v := x₀), h2] at htri
      rw [h1]
      omega
    let v : V₀ := ⟨s'.1 • x₀, ⟨s', rfl⟩⟩
    have hv_mem : v ∈ B_r := by
      rw [Set.mem_preimage, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ (s'.1 • x₀)).coe_dist_eq_edist]
      exact Nat.cast_le.mpr hdist_s'
    let u : H₀ := (rep₀ v)⁻¹ * s'
    have hu_stab : u ∈ St.subgroupOf H₀ := by
      change ((rep₀ v)⁻¹ * s').1 • x₀ = x₀
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_smul, inv_smul_eq_iff, hrep₀ v]
    refine ⟨(v, π₀ u), ⟨hv_mem, ⟨u, hu_stab, rfl⟩⟩, ?_⟩
    change π₀ (rep₀ v) * π₀ ((rep₀ v)⁻¹ * s') = π₀ s'
    rw [← map_mul, mul_inv_cancel_left]
  have hΦSt_fin : (Φ '' (St.subgroupOf H₀ : Set H₀)).Finite := by
    let Img : (H ⧸ H₀) → Set (H₀ ⧸ K_max) :=
      fun q ↦ (fun s : H₀ ↦ Φ s q) '' (St.subgroupOf H₀ : Set H₀)
    have : ∀ q, Finite (Img q) := fun q ↦ (hΦSt_coord_fin q).to_subtype
    have hsub : Φ '' (St.subgroupOf H₀ : Set H₀) ⊆
        Set.range (fun f : (∀ q : H ⧸ H₀, Img q) ↦ fun q ↦ (f q).1) := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨fun q ↦ ⟨Φ s q, ⟨s, hs, rfl⟩⟩, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hStH₀_fin : (πK '' { h : H | h ∈ St ∧ h ∈ H₀ }).Finite := by
    let A : Set (∀ _ : H ⧸ H₀, H₀ ⧸ K_max) := Φ '' (St.subgroupOf H₀ : Set H₀)
    have : Finite A := hΦSt_fin.to_subtype
    have hsub : πK '' { h : H | h ∈ St ∧ h ∈ H₀ } ⊆
        Set.range (fun a : A ↦ πK a.2.choose.1) := by
      rintro _ ⟨h, ⟨hSt, hH₀⟩, rfl⟩
      let s : H₀ := ⟨h, hH₀⟩
      have ha : Φ s ∈ A := ⟨s, hSt, rfl⟩
      let s' : H₀ := ha.choose
      have hs'_eq : Φ s' = Φ s := ha.choose_spec.2
      have hker : s'⁻¹ * s ∈ K.subgroupOf H₀ := by
        rw [← hΦ_ker, MonoidHom.mem_ker, map_mul, map_inv, hs'_eq, inv_mul_cancel]
      refine ⟨⟨Φ s, ha⟩, ?_⟩
      exact QuotientGroup.eq.mpr hker
    exact (Set.finite_range _).subset hsub
  have hSt_x₀_fin : (πK '' (St : Set H)).Finite := by
    let qSt : St → H ⧸ H₀ := fun s ↦ QuotientGroup.mk s.1
    let R_q : Set (H ⧸ H₀) := Set.range qSt
    choose repSt hrepSt using fun q : R_q ↦ q.2
    have : Finite R_q := Set.toFinite R_q |>.to_subtype
    let P_st : Set (R_q × (H ⧸ K)) := Set.univ ×ˢ (πK '' { h : H | h ∈ St ∧ h ∈ H₀ })
    have hP_st_fin : P_st.Finite := (Set.toFinite Set.univ).prod hStH₀_fin
    refine (hP_st_fin.image fun p : R_q × (H ⧸ K) ↦ πK (repSt p.1).1 * p.2).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    let q_s : R_q := ⟨qSt ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩⟩
    let r_s : St := repSt q_s
    have hrs_eq : QuotientGroup.mk r_s.1 = (QuotientGroup.mk s : H ⧸ H₀) := hrepSt q_s
    have hmem_H₀ : r_s.1⁻¹ * s ∈ H₀ := QuotientGroup.eq.mp hrs_eq
    have hmem_St : r_s.1⁻¹ * s ∈ St := mul_mem (inv_mem r_s.2) hs
    refine ⟨(q_s, πK (r_s.1⁻¹ * s)), ⟨trivial, ⟨r_s.1⁻¹ * s, ⟨hmem_St, hmem_H₀⟩, rfl⟩⟩, ?_⟩
    dsimp only
    change πK r_s.1 * πK (r_s.1⁻¹ * s) = πK s
    rw [← map_mul, mul_inv_cancel_left]
  have hSt_all_fin : ∀ x : V, (πK '' (MulAction.stabilizer H x : Set H)).Finite := fun x ↦ by
    obtain ⟨g, hg⟩ := hpre.exists_smul_eq x₀ x
    refine (hSt_x₀_fin.image fun q ↦ πK g * q * (πK g)⁻¹).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    have hconj : g⁻¹ * s * g ∈ St := by
      change (g⁻¹ * s * g) • x₀ = x₀
      rw [mul_smul, mul_smul, hg, show s • x = x from hs, inv_smul_eq_iff, hg]
    refine ⟨πK (g⁻¹ * s * g), ⟨g⁻¹ * s * g, hconj, rfl⟩, ?_⟩
    simp only [map_mul, map_inv]
    group
  exact ⟨K, hK_norm, hK_orb, hHK_vn, hSt_all_fin⟩

/-- Steps 5–6 of the inductive step: given a normal subgroup `K_max ◁ H₀` inside `ker(ψ)` containing
the kernel of the `H₀`-action on `H₀ • x₀`, with `ker(ψ) ⧸ (K_max ∩ ker(ψ))` finitely generated
virtually nilpotent and finite stabilizer image at `x₀`, the quotient `H₀ ⧸ K_max` has weakly
polynomial growth and is therefore virtually nilpotent by the cyclic-extension theorem. -/
private lemma trofimovStrong_succ_cyclicExtension {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hweak : G.HasWeaklyPolynomialVolumeGrowth) (x₀ : V)
    (H₀ : Subgroup H) [hH₀_norm : H₀.Normal] [hH₀_fi : H₀.FiniteIndex]
    (ψ : H₀ →* Multiplicative ℤ) (hψ_surj : Function.Surjective ψ)
    (K_max : Subgroup H₀) [hK_max_norm : K_max.Normal] (hK_max_le_N : K_max ≤ ψ.ker)
    (hNK_fg : Group.FG (ψ.ker ⧸ K_max.subgroupOf ψ.ker))
    (hNK_vn : Group.IsVirtuallyNilpotent (ψ.ker ⧸ K_max.subgroupOf ψ.ker))
    (hfix_Kmax : ∀ h : H₀, (∀ m : H₀, h.1 • (m.1 • x₀) = m.1 • x₀) → h ∈ K_max)
    (hstab_Kmax :
      (QuotientGroup.mk' K_max '' ((MulAction.stabilizer H x₀).subgroupOf H₀ : Set H₀)).Finite) :
    Group.IsVirtuallyNilpotent (H₀ ⧸ K_max) := by
  classical
  have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  let V₀ : Set V := { v : V | ∃ h : H₀, h.1 • x₀ = v }
  let v₀' : V₀ := ⟨x₀, ⟨1, one_smul _ _⟩⟩
  obtain ⟨R₀, hR₀_ge1, hG₀_conn⟩ := exists_connected_orbitPowGraph_of_finiteIndex hconn hpre H₀ x₀
  let G₀ := orbitPowGraph G V₀ R₀
  let _ : G₀.LocallyFinite := locallyFiniteOrbitPowGraph hΔ hconn V₀ R₀
  let act₀ : H₀ →* (G ≃g G) := H.subtype.comp H₀.subtype
  have hinv₀ : ∀ (h : H₀) (v : V), v ∈ V₀ → act₀ h v ∈ V₀ := by
    rintro h _ ⟨m, rfl⟩
    exact ⟨h * m, by simp [act₀, mul_smul]; rfl⟩
  let ι₀ : H₀ →* (G₀ ≃g G₀) := orbitPowGraphIsoHom G V₀ R₀ act₀ hinv₀
  let H₀_bar : Subgroup (G₀ ≃g G₀) := ι₀.range
  have hpre₀ : MulAction.IsPretransitive H₀_bar V₀ :=
    isPretransitive_orbitPowGraphIsoHom_range G R₀ act₀ x₀ V₀ rfl hinv₀
  have hι₀_ker : ι₀.ker ≤ K_max := by
    intro h hh
    refine hfix_Kmax h fun m ↦ ?_
    let u : V₀ := ⟨m.1 • x₀, ⟨m, rfl⟩⟩
    have h1 : ι₀ h u = u := by rw [MonoidHom.mem_ker.mp hh]; rfl
    have h2 : (ι₀ h u).1 = u.1 := congrArg Subtype.val h1
    rw [orbitPowGraphIsoHom_apply] at h2
    exact h2
  let π₀ : H₀ →* H₀ ⧸ K_max := QuotientGroup.mk' K_max
  have hφ₀_wd : ∀ h : H₀, π₀ (ι₀.rangeRestrict h).2.choose = π₀ h := fun h ↦ by
    let h' : H₀ := (ι₀.rangeRestrict h).2.choose
    have hh' : ι₀ h' = ι₀ h := (ι₀.rangeRestrict h).2.choose_spec
    have hker : h'⁻¹ * h ∈ ι₀.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hh', inv_mul_cancel]
    exact QuotientGroup.eq.mpr (hι₀_ker hker)
  let φ₀ : H₀_bar →* H₀ ⧸ K_max :=
    { toFun := fun y ↦ π₀ y.2.choose
      map_one' := by
        change π₀ (1 : H₀_bar).2.choose = 1
        rw [← map_one ι₀.rangeRestrict, hφ₀_wd 1, map_one]
      map_mul' := fun y₁ y₂ ↦ by
        obtain ⟨h₁, rfl⟩ := ι₀.rangeRestrict_surjective y₁
        obtain ⟨h₂, rfl⟩ := ι₀.rangeRestrict_surjective y₂
        change π₀ (ι₀.rangeRestrict h₁ * ι₀.rangeRestrict h₂).2.choose =
          π₀ (ι₀.rangeRestrict h₁).2.choose * π₀ (ι₀.rangeRestrict h₂).2.choose
        rw [← map_mul, hφ₀_wd, hφ₀_wd, hφ₀_wd, map_mul] }
  have hφ₀_surj : Function.Surjective φ₀ := fun q ↦ by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨ι₀.rangeRestrict h, hφ₀_wd h⟩
  have hφ₀_stab : (φ₀ '' (MulAction.stabilizer H₀_bar v₀' : Set H₀_bar)).Finite := by
    refine hstab_Kmax.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    let h : H₀ := y.2.choose
    have hh_eq : ι₀ h = y.1 := y.2.choose_spec
    have hh_stab : h ∈ (MulAction.stabilizer H x₀).subgroupOf H₀ := by
      change h.1 • x₀ = x₀
      have h1 : (y.1 v₀').1 = x₀ := congrArg Subtype.val hy
      rw [← hh_eq, orbitPowGraphIsoHom_apply] at h1
      exact h1
    exact ⟨h, hh_stab, rfl⟩
  have hG₀_weak : G₀.HasWeaklyPolynomialVolumeGrowth :=
    hasWeaklyPolynomialVolumeGrowth_orbitPowGraph hconn hpre hweak V₀ R₀ hR₀_ge1
  have hvt₀ : G₀.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre₀
  obtain ⟨Δ₀, hΔ₀⟩ := hvt₀.exists_hasBoundedDegree
  obtain ⟨S_r, hS_r, hweak_r⟩ :=
    exists_isFiniteSymmGenSet_weaklyPolynomial_of_finite_stabilizer_image hΔ₀ hG₀_conn hpre₀
      hG₀_weak v₀' φ₀ hφ₀_stab
  have hr_surj : Function.Surjective φ₀.range.subtype := fun q ↦
    let ⟨y, hy⟩ := hφ₀_surj q; ⟨⟨q, y, hy⟩, rfl⟩
  obtain ⟨S_Q, hS_Q, hweak_Q⟩ := exists_weaklyPolynomial_of_surjective hS_r hweak_r hr_surj
  -- Cyclic extension `1 → N / K_max → H₀ / K_max → ℤ → 1` gives virtual nilpotency.
  let ψ_bar : H₀ ⧸ K_max →* Multiplicative ℤ :=
    QuotientGroup.lift K_max ψ fun h hh ↦ hK_max_le_N hh
  have hψ_bar_surj : Function.Surjective ψ_bar := fun z ↦
    let ⟨h, hh⟩ := hψ_surj z; ⟨π₀ h, by simpa [ψ_bar, π₀] using hh⟩
  let f_ker : ψ.ker →* ψ_bar.ker :=
    { toFun := fun n ↦ ⟨π₀ n.1, by
        change ψ_bar (QuotientGroup.mk n.1) = 1
        rw [QuotientGroup.lift_mk]
        exact n.2⟩
      map_one' := Subtype.ext (map_one π₀)
      map_mul' := fun a b ↦ Subtype.ext (map_mul π₀ a.1 b.1) }
  let lift_ker : ψ.ker ⧸ K_max.subgroupOf ψ.ker →* ψ_bar.ker :=
    QuotientGroup.lift (K_max.subgroupOf ψ.ker) f_ker fun n hn ↦
      Subtype.ext ((QuotientGroup.eq_one_iff n.1).mpr hn)
  have hlift_ker_surj : Function.Surjective lift_ker := by
    rintro ⟨q, hq⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨QuotientGroup.mk ⟨h, by simpa [ψ_bar] using hq⟩, Subtype.ext ?_⟩
    simp [lift_ker, f_ker, π₀]
  let _ : Group.FG (ψ.ker ⧸ K_max.subgroupOf ψ.ker) := hNK_fg
  have hker_fg : Group.FG ψ_bar.ker := Group.fg_of_surjective (f := lift_ker) hlift_ker_surj
  have hker_vn : Group.IsVirtuallyNilpotent ψ_bar.ker :=
    Group.isVirtuallyNilpotent_of_surjective lift_ker hlift_ker_surj hNK_vn
  exact isVirtuallyNilpotent_of_normal_virtuallyNilpotent_cyclicQuotient hS_Q hweak_Q
    ψ_bar.ker hker_fg hker_vn ψ_bar hψ_bar_surj rfl

/-- Generic quotient pullback isomorphism `N ⧸ K_bar.comap ι ≃* H_N ⧸ K_bar` for a surjective
homomorphism `ι : N →* H_N` and normal subgroup `K_bar ◁ H_N`, keeping `Group.FG` and virtual
nilpotency transfer completely opaque to heavy graph types. -/
private lemma pullback_quotient_transfer {N H_N : Type*} [Group N] [Group H_N]
    (ι : N →* H_N) (hι_surj : Function.Surjective ι)
    (K_bar : Subgroup H_N) [hK_bar_norm : K_bar.Normal]
    (hfg_range : Group.FG (QuotientGroup.mk' K_bar).range)
    (hvn_bar : Group.IsVirtuallyNilpotent (H_N ⧸ K_bar)) :
    let K_N : Subgroup N := K_bar.comap ι
    have : K_N.Normal := hK_bar_norm.comap ι
    Group.FG (N ⧸ K_N) ∧ Group.IsVirtuallyNilpotent (N ⧸ K_N) := by
  let K_N : Subgroup N := K_bar.comap ι
  have hK_N_norm : K_N.Normal := hK_bar_norm.comap ι
  let qN : N →* H_N ⧸ K_bar := (QuotientGroup.mk' K_bar).comp ι
  have hqN_surj : Function.Surjective qN := (QuotientGroup.mk'_surjective K_bar).comp hι_surj
  have hqN_ker : qN.ker = K_N := by
    ext n
    simp [qN, K_N, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  let eN : N ⧸ K_N ≃* H_N ⧸ K_bar :=
    (QuotientGroup.quotientMulEquivOfEq hqN_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective qN hqN_surj)
  have hsub_surj : Function.Surjective (QuotientGroup.mk' K_bar).range.subtype := fun q ↦
    let ⟨y, hy⟩ := QuotientGroup.mk'_surjective K_bar q; ⟨⟨q, y, hy⟩, rfl⟩
  let _ : Group.FG (QuotientGroup.mk' K_bar).range := hfg_range
  let _ : Group.FG (H_N ⧸ K_bar) :=
    Group.fg_of_surjective (f := (QuotientGroup.mk' K_bar).range.subtype) hsub_surj
  have hKN_fg : Group.FG (N ⧸ K_N) :=
    Group.fg_of_surjective (f := eN.symm.toMonoidHom) eN.symm.surjective
  have hKN_vn : Group.IsVirtuallyNilpotent (N ⧸ K_N) :=
    Group.isVirtuallyNilpotent_of_surjective eN.symm.toMonoidHom eN.symm.surjective hvn_bar
  exact ⟨hKN_fg, hKN_vn⟩

/-- Finiteness of vertex-stabilizer image in `H ⧸ K` implies `Group.FG (QuotientGroup.mk' K).range`.
Isolated in a standalone lemma so typeclass resolution on `G` never unfolds orbit power graphs. -/
private lemma fg_quotient_range_of_finite_stabilizer_image {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (x₀ : V) (K : Subgroup H) [K.Normal]
    (hstab : ((QuotientGroup.mk' K) '' (MulAction.stabilizer H x₀ : Set H)).Finite) :
    Group.FG (QuotientGroup.mk' K).range := by
  have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  obtain ⟨S, hS, -⟩ :=
    exists_isFiniteSymmGenSet_range_of_finite_stabilizer_image hΔ hconn hpre x₀
      (QuotientGroup.mk' K) hstab
  exact Group.fg_iff.mpr ⟨S, hS.closure_eq_top, hS.finite⟩

/-- Steps 3–7 of the inductive step, factored out once the kernel orbit power graph `G_N` and the
inductive witness `K_bar ◁ ι_N.range` have been produced. -/
private lemma trofimovStrong_succ_assemble.{u} {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (hweak : G.HasWeaklyPolynomialVolumeGrowth) (x₀ : V)
    (H₀ : Subgroup H) [hH₀_norm : H₀.Normal] [hH₀_fi : H₀.FiniteIndex]
    (ψ : H₀ →* Multiplicative ℤ) (hψ_surj : Function.Surjective ψ)
    (hψ_stab : (MulAction.stabilizer H x₀).subgroupOf H₀ ≤ ψ.ker)
    (R : ℕ) (hGN_conn : (orbitPowGraph G { v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v } R).Connected)
    (ι_N : ψ.ker →* (orbitPowGraph G { v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v } R ≃g
      orbitPowGraph G { v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v } R))
    (hι_N : ∀ (n : ψ.ker) (u : ({ v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v } : Set V)),
      (ι_N n u).1 = n.1.1 • u.1)
    (hpreN : MulAction.IsPretransitive ι_N.range ({ v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v } : Set V))
    (K_bar : Subgroup ι_N.range) [hK_bar_norm : K_bar.Normal]
    (hK_bar_orb : ∀ x : ({ v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v } : Set V),
      (MulAction.orbit K_bar x).Finite)
    (hK_bar_vn : Group.IsVirtuallyNilpotent (ι_N.range ⧸ K_bar))
    (hK_bar_stab : ∀ x : ({ v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v } : Set V),
      ((QuotientGroup.mk' K_bar) '' (MulAction.stabilizer ι_N.range x : Set ι_N.range)).Finite) :
    ∃ (K : Subgroup H) (_ : K.Normal),
      (∀ x : V, (MulAction.orbit K x).Finite) ∧
      Group.IsVirtuallyNilpotent (H ⧸ K) ∧
      (∀ x : V, ((QuotientGroup.mk' K) '' (MulAction.stabilizer H x : Set H)).Finite) := by
  classical
  let N : Subgroup H₀ := ψ.ker
  have hN_norm : N.Normal := MonoidHom.normal_ker ψ
  let V_N : Set V := { v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v }
  let v₀ : V_N := ⟨x₀, ⟨1, one_smul _ _⟩⟩
  let G_N := orbitPowGraph G V_N R
  let _ : G_N.LocallyFinite := locallyFiniteOrbitPowGraph hΔ hconn V_N R
  let H_N : Subgroup (G_N ≃g G_N) := ι_N.range
  let K_N : Subgroup ψ.ker := K_bar.comap ι_N.rangeRestrict
  have hK_N_norm : K_N.Normal := hK_bar_norm.comap ι_N.rangeRestrict
  have hfg_bar_range : Group.FG (QuotientGroup.mk' K_bar).range :=
    fg_quotient_range_of_finite_stabilizer_image hGN_conn hpreN v₀ K_bar (hK_bar_stab v₀)
  obtain ⟨hKN_fg, hKN_vn⟩ :=
    pullback_quotient_transfer ι_N.rangeRestrict ι_N.rangeRestrict_surjective K_bar
      hfg_bar_range hK_bar_vn
  have hKN_orb_all : ∀ x : V, (MulAction.orbit (K_N.map N.subtype) x).Finite := by
    let O₀_fin : Finset V_N := (hK_bar_orb v₀).toFinset
    let D_KN : ℕ := O₀_fin.sup fun v ↦ G.dist x₀ v.1
    intro x
    refine (hΔ.finite_vertexMetricBall (D_KN + G.dist x₀ x) x₀).subset ?_
    rintro _ ⟨k, rfl⟩
    rcases k.2 with ⟨a, ha, haeq⟩
    have ha_mem : ι_N.rangeRestrict a ∈ K_bar := ha
    let v_a : V_N := (⟨ι_N.rangeRestrict a, ha_mem⟩ : K_bar) • v₀
    have hva_in : v_a ∈ O₀_fin :=
      (hK_bar_orb v₀).mem_toFinset.mpr ⟨⟨ι_N.rangeRestrict a, ha_mem⟩, rfl⟩
    have hda : G.dist x₀ (k.1.1 • x₀) ≤ D_KN := by
      have hv_eq : v_a.1 = k.1.1 • x₀ := by
        change (ι_N a v₀).1 = k.1.1 • x₀
        rw [hι_N a v₀, ← haeq]
        rfl
      rw [← hv_eq]
      exact Finset.le_sup (f := fun v : V_N ↦ G.dist x₀ v.1) hva_in
    have hshift : G.dist (k.1.1 • x₀) (k.1.1 • x) = G.dist x₀ x := k.1.1.1.dist_eq x₀ x
    have htri := hconn.dist_triangle (u := x₀) (v := k.1.1 • x₀) (w := k.1.1 • x)
    rw [hshift] at htri
    rw [mem_vertexMetricBall, G.edist_comm]
    change G.edist x₀ (k.1.1 • x) ≤ _
    rw [← (hconn x₀ (k.1.1 • x)).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (by omega)
  -- Step 4: Maximal `H₀`-normal finite-orbit subgroup `K_max ◁ H₀` with `K_N ≤ K_max ≤ N`.
  obtain ⟨K_max, hK_max_norm, hK_max_le_N, hKN_le_Kmax, hK_max_orb, hNK_fg, hNK_vn⟩ :=
    exists_maximal_normal_finite_orbit_subgroup N K_N hKN_fg hKN_vn hKN_orb_all
  -- Finite stabilizer image in `H₀ ⧸ K_max` and kernel containment.
  have hfix_Kmax : ∀ h : H₀, (∀ m : H₀, h.1 • (m.1 • x₀) = m.1 • x₀) → h ∈ K_max := by
    intro h hfix
    have hhN : h ∈ ψ.ker := hψ_stab (by change h.1 • x₀ = x₀; simpa using hfix 1)
    let n : ψ.ker := ⟨h, hhN⟩
    have hn_ker : ι_N n = 1 := by
      apply RelIso.ext; intro u; apply Subtype.ext
      rw [hι_N n u]
      rcases u.2 with ⟨m, hm⟩
      simpa [hm] using hfix m.1
    have hn_KN : n ∈ K_N := by
      change ι_N.rangeRestrict n ∈ K_bar
      have : ι_N.rangeRestrict n = 1 := Subtype.ext hn_ker
      rw [this]; exact one_mem K_bar
    exact hKN_le_Kmax ⟨n, hn_KN, rfl⟩
  let π₀ : H₀ →* H₀ ⧸ K_max := QuotientGroup.mk' K_max
  have hstab_Kmax :
      (π₀ '' ((MulAction.stabilizer H x₀).subgroupOf H₀ : Set H₀)).Finite := by
    let S₀ : Set H₀ := (MulAction.stabilizer H x₀).subgroupOf H₀
    let f : S₀ → H_N ⧸ K_bar := fun s ↦
      QuotientGroup.mk' K_bar (ι_N.rangeRestrict ⟨s.1, hψ_stab s.2⟩)
    have hf_fin : (Set.range f).Finite := by
      refine (hK_bar_stab v₀).subset ?_
      rintro _ ⟨s, rfl⟩
      refine ⟨ι_N.rangeRestrict ⟨s.1, hψ_stab s.2⟩, ?_, rfl⟩
      apply Subtype.ext
      change (ι_N ⟨s.1, hψ_stab s.2⟩ v₀).1 = x₀
      rw [hι_N]
      exact s.2
    have : Finite (Set.range f) := hf_fin.to_subtype
    choose rep hrep using fun q : Set.range f ↦ q.2
    refine (Set.finite_range fun q : Set.range f ↦ π₀ (rep q).1).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    let q : Set.range f := ⟨f ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩
    refine ⟨q, ?_⟩
    have hq_eq : f (rep q) = f ⟨h, hh⟩ := hrep q
    have hker : (⟨(rep q).1, hψ_stab (rep q).2⟩ : ψ.ker)⁻¹ * ⟨h, hψ_stab hh⟩ ∈ K_N := by
      change ι_N.rangeRestrict _ ∈ K_bar
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.mp hq_eq
    exact QuotientGroup.eq.mpr (hKN_le_Kmax ⟨_, hker, rfl⟩)
  -- Steps 5–6: Cyclic extension gives virtual nilpotency of `H₀ ⧸ K_max`.
  have hH₀_Kmax_vn : Group.IsVirtuallyNilpotent (H₀ ⧸ K_max) :=
    trofimovStrong_succ_cyclicExtension hconn hpre hweak x₀ H₀ ψ hψ_surj K_max
      hK_max_le_N hNK_fg hNK_vn hfix_Kmax hstab_Kmax
  -- Step 7: Pass to the normal core `K ◁ H`.
  exact normalCore_descent_step hΔ hconn hpre x₀ H₀ K_max hK_max_orb hH₀_Kmax_vn hstab_Kmax

/-- Inductive step `d → d + 1` of Trofimov's theorem. -/
private lemma trofimovStrong_succ.{u} {d : ℕ} (ih : TrofimovStrong.{u} d) :
    TrofimovStrong.{u} (d + 1) := by
  intro V _ G _ hconn H hpre ⟨C, hC, u, hu_mono, hu_pos, hbound⟩
  classical
  rcases finite_or_infinite V with hfin | hinf
  · exact trofimovStrong_of_finite
  · let x₀ : V := Classical.arbitrary V
    have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
    obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
    have hweak : G.HasWeaklyPolynomialVolumeGrowth :=
      ⟨C, hC, d + 1, u, hu_mono, hu_pos, hbound⟩
    -- Step 1: Normal finite-index `H₀ ◁ H` and surjective `ψ : H₀ →* Multiplicative ℤ`.
    obtain ⟨H₀, hH₀_norm, hH₀_fi, ψ, hψ_surj, hψ_stab⟩ :=
      exists_normal_finiteIndex_surj_int hconn hpre hweak x₀
    -- Step 2: Connected orbit power graph `G_N` on `V_N = ker(ψ) • x₀` of degree `d`.
    let V_N : Set V := { v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v }
    have : Nonempty V_N := ⟨⟨x₀, ⟨1, one_smul _ _⟩⟩⟩
    obtain ⟨R, hR_ge1, hGN_conn⟩ :=
      exists_connected_orbitPowGraph_ker hconn hpre hweak x₀ H₀ ψ hψ_surj hψ_stab
    let G_N := orbitPowGraph G V_N R
    let _ : G_N.LocallyFinite := locallyFiniteOrbitPowGraph hΔ hconn V_N R
    let actN : ψ.ker →* (G ≃g G) := (H.subtype.comp H₀.subtype).comp ψ.ker.subtype
    let hinvN : ∀ (n : ψ.ker) (v : V), v ∈ V_N → actN n v ∈ V_N :=
      fun n _ h ↦ let ⟨m, hm⟩ := h; ⟨n * m, by simp [actN, mul_smul, ← hm]; rfl⟩
    let ι_N : ψ.ker →* (G_N ≃g G_N) := orbitPowGraphIsoHom G V_N R actN hinvN
    have hpreN : MulAction.IsPretransitive ι_N.range V_N :=
      isPretransitive_orbitPowGraphIsoHom_range G R actN x₀ V_N rfl hinvN
    have hdeg_drop := hasWeaklyPolynomialVolumeGrowth_ker_degree_drop hconn hpre x₀ H₀ ψ
      hψ_surj hψ_stab d C hC u hu_mono hu_pos hbound R hR_ge1
    -- Step 3: Apply induction hypothesis to `(V_N, G_N, ι_N.range)` and assemble.
    obtain ⟨K_bar, hK_bar_norm, hK_bar_orb, hK_bar_vn, hK_bar_stab⟩ :=
      ih hGN_conn hpreN hdeg_drop
    exact trofimovStrong_succ_assemble hΔ hconn hpre hweak x₀ H₀ ψ hψ_surj hψ_stab
      R hGN_conn ι_N (fun n u ↦ rfl) hpreN K_bar hK_bar_orb hK_bar_vn hK_bar_stab

/-- Full inductive proof of `TrofimovStrong d` for all `d : ℕ`. -/
private lemma trofimovStrong_all.{u} (d : ℕ) : TrofimovStrong.{u} d := by
  induction d with
  | zero => exact trofimovStrong_zero.{u}
  | succ d ih => exact trofimovStrong_succ.{u} ih

/-- **Proof (under standard Lean axioms) of Trofimov's Vertex-Transitive Polynomial Growth
  Theorem**:
every connected
locally finite simple graph `G` on a nonempty vertex type `V` in universe `u` with a
vertex-transitive subgroup `H ≤ (G ≃g G)` and weakly polynomial volume growth admits a normal
subgroup `K ◁ H` with finite vertex orbits such that `H ⧸ K` is finitely generated virtually
nilpotent and `G` is quasi-isometric to a Cayley graph of `H ⧸ K`. -/
theorem trofimov_polynomialGrowth_proof.{u} {V : Type u} [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (hweak : G.HasWeaklyPolynomialVolumeGrowth) :
    G.HasVirtuallyNilpotentQuotient H := by
  obtain ⟨C, hC, d, u, hu_mono, hu_pos, hbound⟩ := hweak
  obtain ⟨K, hK_norm, horb, hvn, hstab⟩ :=
    trofimovStrong_all.{u} d hconn hpre ⟨C, hC, u, hu_mono, hu_pos, hbound⟩
  exact hasVirtuallyNilpotentQuotient_of_finite_orbit_and_stabilizer_image
    hconn hpre K horb hvn hstab

end TrofimovDescent

end SimpleGraph
