module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.CompactLinear
public import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Semidirect Cyclic Extensions of Virtually Nilpotent Groups and Maximal Finite-Orbit Subgroups

Under standard Lean axioms, algebraic pillars for the inductive descent of Trofimov's theorem:

1. Closure properties of `Group.IsVirtuallyNilpotent` (finite groups, finite-index overgroups,
   injections, surjections, finite products).
2. Existence of a maximal normal subgroup of `N ◁ H₀` with finite vertex orbits on `V`, which is
   automatically normal in `H₀` (via the Noetherian subgroup lattice of finitely generated virtually
   nilpotent groups).
3. Virtual nilpotency of weakly polynomial extensions `1 → N → Γ → ℤ → 1` with `N` finitely
   generated virtually nilpotent (Wolf's exponential-growth eigenvalue bound on lower central
   factors, Kronecker's theorem on algebraic integers, unipotent power reduction).
-/

@[expose] public section

open Set Finset BigOperators Matrix Polynomial IntermediateField
open scoped Pointwise commutatorElement

/-! ### 1. standard Lean axioms Closure Properties of `Group.IsVirtuallyNilpotent` -/

section VirtualNilpotencyClosure

namespace Group

/-- Every finite group is virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_finite {G : Type*} [Group G] [Finite G] :
    Group.IsVirtuallyNilpotent G := by
  rw [Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep]
  have hfi : (⊥ : Subgroup G).FiniteIndex := by
    have : Finite (G ⧸ (⊥ : Subgroup G)) :=
      Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨⊥, 0, hfi, ?_⟩
  rw [Group.isNilpotentOfStep_iff]
  exact eq_bot_iff.mpr fun x _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim x 1)

/-- If a finite-index subgroup `H ≤ G` is virtually nilpotent, then `G` is virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_finiteIndex_subgroup {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (hH : Group.IsVirtuallyNilpotent H) : Group.IsVirtuallyNilpotent G := by
  obtain ⟨K, s, hK_fi, hK_step⟩ :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep H).mp hH
  let K' : Subgroup G := K.map H.subtype
  have hK'_le : K' ≤ H := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have hK'_fi : K'.FiniteIndex := by
    have hrel : K'.relIndex H = K.index := by
      rw [Subgroup.relIndex, Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
    have hmul : K'.relIndex H * H.index = K'.index := Subgroup.relIndex_mul_index hK'_le
    refine ⟨?_⟩
    rw [← hmul, hrel]
    exact mul_ne_zero hK_fi.index_ne_zero H.index_ne_zero
  let e : K ≃* K' := K.equivMapOfInjective H.subtype Subtype.val_injective
  exact (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mpr
    ⟨K', s, hK'_fi, (Group.isNilpotentOfStep_congr e).mp hK_step⟩

/-- Virtual nilpotency pulls back along injective group homomorphisms. -/
theorem isVirtuallyNilpotent_of_injective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Injective f) (h₂ : Group.IsVirtuallyNilpotent G₂) :
    Group.IsVirtuallyNilpotent G₁ := by
  obtain ⟨K, s, hK_fi, hK_step⟩ :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G₂).mp h₂
  let K₁ : Subgroup G₁ := K.comap f
  have hK₁_fi : K₁.FiniteIndex := by
    have : Finite (G₂ ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    let φ : G₁ ⧸ K₁ → G₂ ⧸ K :=
      Quotient.lift (fun g ↦ QuotientGroup.mk (f g)) fun a b hab ↦ by
        exact QuotientGroup.eq.mpr
          (by simpa [K₁, map_mul, map_inv] using QuotientGroup.leftRel_apply.mp hab)
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      apply QuotientGroup.eq.mpr
      have hmem : (f a)⁻¹ * f b ∈ K := QuotientGroup.eq.mp hxy
      simpa [K₁, map_mul, map_inv] using hmem
    have : Finite (G₁ ⧸ K₁) := Finite.of_injective φ hφ_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  let g : K₁ →* K := (f.comp K₁.subtype).codRestrict K fun x ↦ x.2
  have hg_inj : Function.Injective g := fun x y hxy ↦
    Subtype.ext (hf (congrArg Subtype.val hxy))
  let e : K₁ ≃* g.range := MulEquiv.ofBijective g.rangeRestrict
    ⟨fun x y h ↦ hg_inj (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  have hstep : Group.IsNilpotentOfStep K₁ s :=
    (Group.isNilpotentOfStep_congr e).mpr (hK_step.subgroup g.range)
  exact (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G₁).mpr ⟨K₁, s, hK₁_fi, hstep⟩

/-- Virtual nilpotency pushes forward along surjective group homomorphisms. -/
theorem isVirtuallyNilpotent_of_surjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Surjective f) (h₁ : Group.IsVirtuallyNilpotent G₁) :
    Group.IsVirtuallyNilpotent G₂ := by
  obtain ⟨K, s, hK_fi, hK_step⟩ :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G₁).mp h₁
  let K₂ : Subgroup G₂ := K.map f
  have hK₂_fi : K₂.FiniteIndex := by
    have : Finite (G₁ ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    let φ : G₁ ⧸ K → G₂ ⧸ K₂ :=
      Quotient.lift (fun g ↦ QuotientGroup.mk (f g)) fun a b hab ↦ by
        exact QuotientGroup.eq.mpr
          ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab, by simp [map_mul, map_inv]⟩
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨QuotientGroup.mk x, rfl⟩
    have : Finite (G₂ ⧸ K₂) := Finite.of_surjective φ hφ_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  let g : K →* K₂ := (f.comp K.subtype).codRestrict K₂ fun x ↦ ⟨x.1, x.2, rfl⟩
  have hg_surj : Function.Surjective g := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  exact (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G₂).mpr
    ⟨K₂, s, hK₂_fi, hK_step.of_surjective hg_surj⟩

/-- A finite direct product of virtually nilpotent groups is virtually nilpotent. -/
theorem isVirtuallyNilpotent_pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    (h : ∀ i, Group.IsVirtuallyNilpotent (G i)) : Group.IsVirtuallyNilpotent (∀ i, G i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i, ∃ (K : Subgroup (G i)) (s : ℕ), K.FiniteIndex ∧ Group.IsNilpotentOfStep K s :=
    fun i ↦ (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep (G i)).mp (h i)
  choose K s hK_fi hK_step using hex
  let S : ℕ := Finset.univ.sup s
  let Kpi : Subgroup (∀ i, G i) :=
    { carrier := { f | ∀ i, f i ∈ K i }
      one_mem' := fun i ↦ one_mem (K i)
      mul_mem' := fun ha hb i ↦ mul_mem (ha i) (hb i)
      inv_mem' := fun ha i ↦ inv_mem (ha i) }
  have hKpi_fi : Kpi.FiniteIndex := by
    have : ∀ i, Finite (G i ⧸ K i) := fun i ↦
      @Subgroup.finite_quotient_of_finiteIndex _ _ (K i) (hK_fi i)
    let φ : (∀ i, G i) ⧸ Kpi → (∀ i, G i ⧸ K i) :=
      Quotient.lift (fun f i ↦ QuotientGroup.mk (f i)) fun f₁ f₂ hrel ↦ by
        ext i
        exact QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply.mp hrel) i)
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      obtain ⟨f₁, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨f₂, rfl⟩ := QuotientGroup.mk_surjective y
      apply QuotientGroup.eq.mpr
      intro i
      exact QuotientGroup.eq.mp (congrFun hxy i)
    have : Finite ((∀ i, G i) ⧸ Kpi) := Finite.of_injective φ hφ_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  let e : Kpi ≃* (∀ i, K i) :=
    { toFun := fun f i ↦ ⟨f.1 i, f.2 i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hpi_step : Group.IsNilpotentOfStep (∀ i, K i) S := by
    rw [Group.isNilpotentOfStep_iff]
    refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
    funext i
    have hle := Group.map_lowerCentralSeriesOne_le
      (Pi.evalMonoidHom (fun j ↦ (K j : Type _)) i) (S + 1)
    have him : x i ∈ Group.lowerCentralSeriesOne (K i) (S + 1) := hle ⟨x, hx, rfl⟩
    have hbot : Group.lowerCentralSeriesOne (K i) (S + 1) = ⊥ :=
      (hK_step i).mono (Finset.le_sup (Finset.mem_univ i))
    rw [hbot] at him
    exact Subgroup.mem_bot.mp him
  exact (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep (∀ i, G i)).mpr
    ⟨Kpi, S, hKpi_fi, (Group.isNilpotentOfStep_congr e).mpr hpi_step⟩

end Group

end VirtualNilpotencyClosure

/-! ### 2. Maximal Normal Finite-Orbit Subgroup -/

section MaximalFiniteOrbit

/-- Every element of `M₁ ⊔ M₂` factors as `a * b` with `a ∈ M₁, b ∈ M₂` when `M₁ ◁ G`. -/
theorem mem_sup_of_normal {G : Type*} [Group G] {M₁ M₂ : Subgroup G} [hM₁ : M₁.Normal]
    {g : G} (hg : g ∈ M₁ ⊔ M₂) : ∃ a ∈ M₁, ∃ b ∈ M₂, g = a * b := by
  let P : Subgroup G :=
    { carrier := { x | ∃ a ∈ M₁, ∃ b ∈ M₂, x = a * b }
      one_mem' := ⟨1, one_mem M₁, 1, one_mem M₂, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * (b₁ * a₂ * b₁⁻¹), mul_mem ha₁ (hM₁.conj_mem a₂ ha₂ b₁),
          b₁ * b₂, mul_mem hb₁ hb₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨b⁻¹ * a⁻¹ * b, by simpa [inv_inv] using hM₁.conj_mem a⁻¹ (inv_mem ha) b⁻¹,
          b⁻¹, inv_mem hb, ?_⟩
        group }
  have hle : M₁ ⊔ M₂ ≤ P := sup_le
    (fun a ha ↦ ⟨a, ha, 1, one_mem M₂, (mul_one a).symm⟩)
    (fun b hb ↦ ⟨1, one_mem M₁, b, hb, (one_mul b).symm⟩)
  exact hle hg

/-- **Maximal normal finite-orbit subgroup**: if `N ◁ H₀`, `H₀` acts on `V`, and `K_N ◁ N` has
finite orbits on `V` with `N ⧸ K_N` finitely generated virtually nilpotent, then there is a subgroup
`K_max ◁ H₀` with `K_N ≤ K_max ≤ N`, finite orbits on `V`, and `N ⧸ K_max` finitely generated
virtually nilpotent. -/
theorem exists_maximal_normal_finite_orbit_subgroup {H₀ V : Type*} [Group H₀] [MulAction H₀ V]
    (N : Subgroup H₀) [hN : N.Normal] (K_N : Subgroup N) [hK_N : K_N.Normal]
    (hfg : Group.FG (N ⧸ K_N)) (hvn : Group.IsVirtuallyNilpotent (N ⧸ K_N))
    (horb : ∀ x : V, (MulAction.orbit (K_N.map N.subtype) x).Finite) :
    ∃ (K_max : Subgroup H₀) (_ : K_max.Normal), K_max ≤ N ∧ K_N.map N.subtype ≤ K_max ∧
      (∀ x : V, (MulAction.orbit K_max x).Finite) ∧
      Group.FG (N ⧸ K_max.subgroupOf N) ∧
      Group.IsVirtuallyNilpotent (N ⧸ K_max.subgroupOf N) := by
  let Q := N ⧸ K_N
  let π : N →* Q := QuotientGroup.mk' K_N
  have hvp : Group.IsVirtuallyPolycyclic Q :=
    Group.IsVirtuallyPolycyclic.of_fg_isVirtuallyNilpotent hvn
  have hwf : WellFoundedGT (Subgroup Q) :=
    @Group.IsVirtuallyPolycyclic.instWellFoundedGTSubgroup Q _ hvp
  let 𝒮 : Set (Subgroup Q) :=
    { L : Subgroup Q | L.Normal ∧ ∀ x : V, (MulAction.orbit ((L.comap π).map N.subtype) x).Finite }
  have hbot_mem : (⊥ : Subgroup Q) ∈ 𝒮 := by
    refine ⟨inferInstance, fun x ↦ ?_⟩
    have hcom : (⊥ : Subgroup Q).comap π = K_N := by
      ext n; exact QuotientGroup.eq_one_iff n
    rw [hcom]
    exact horb x
  obtain ⟨L₀, hL₀_mem, hL₀_max⟩ :=
    @Subgroup.exists_maximal_of_nonempty Q _ hwf 𝒮 ⟨⊥, hbot_mem⟩
  let M : Subgroup N := L₀.comap π
  have hM_norm : M.Normal := hL₀_mem.1.comap π
  have hK_le_M : K_N ≤ M := by
    intro n hn
    change π n ∈ L₀
    have h1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [h1]; exact one_mem L₀
  let K_max : Subgroup H₀ := M.map N.subtype
  have hK_max_le : K_max ≤ N := by
    rintro _ ⟨n, -, rfl⟩; exact n.2
  have hK_N_le : K_N.map N.subtype ≤ K_max := Subgroup.map_mono hK_le_M
  have hK_max_orb : ∀ x : V, (MulAction.orbit K_max x).Finite := hL₀_mem.2
  have hK_max_norm : K_max.Normal := by
    refine ⟨fun k hk h ↦ ?_⟩
    rcases hk with ⟨m, hmM, rfl⟩
    let τ : N ≃* N :=
      { toFun := fun n ↦ ⟨h * n.1 * h⁻¹, hN.conj_mem n.1 n.2 h⟩
        invFun := fun n ↦ ⟨h⁻¹ * n.1 * h, by simpa [inv_inv] using hN.conj_mem n.1 n.2 h⁻¹⟩
        left_inv := fun n ↦ Subtype.ext (by group)
        right_inv := fun n ↦ Subtype.ext (by group)
        map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    let M' : Subgroup N := M.map τ.toMonoidHom
    have hM'_norm : M'.Normal := by
      refine ⟨fun x hx n ↦ ?_⟩
      rcases hx with ⟨a, haM, rfl⟩
      refine ⟨τ.symm n * a * (τ.symm n)⁻¹, hM_norm.conj_mem a haM (τ.symm n), ?_⟩
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul, map_inv,
        MulEquiv.apply_symm_apply]
    have hM'_orb : ∀ x : V, (MulAction.orbit (M'.map N.subtype) x).Finite := fun x ↦ by
      have hsub : MulAction.orbit (M'.map N.subtype) x ⊆
          (h • ·) '' MulAction.orbit K_max (h⁻¹ • x) := by
        rintro _ ⟨⟨_, ⟨_, ⟨a, haM, rfl⟩, rfl⟩⟩, rfl⟩
        refine ⟨(⟨a.1, ⟨a, haM, rfl⟩⟩ : K_max) • (h⁻¹ • x), ⟨⟨a.1, ⟨a, haM, rfl⟩⟩, rfl⟩, ?_⟩
        change h • (a.1 • (h⁻¹ • x)) = (h * a.1 * h⁻¹) • x
        simp only [mul_smul]
      exact ((hK_max_orb (h⁻¹ • x)).image _).subset hsub
    let J : Subgroup N := M ⊔ M'
    have hJ_norm : J.Normal := Subgroup.sup_normal M M'
    have hJ_orb : ∀ x : V, (MulAction.orbit (J.map N.subtype) x).Finite := fun x ↦ by
      have hsub : MulAction.orbit (J.map N.subtype) x ⊆
          ⋃ y ∈ MulAction.orbit (M'.map N.subtype) x, MulAction.orbit K_max y := by
        rintro _ ⟨⟨_, ⟨g, hgJ, rfl⟩⟩, rfl⟩
        obtain ⟨a, haM, b, hbM', rfl⟩ := mem_sup_of_normal hgJ
        exact Set.mem_iUnion₂.mpr ⟨b.1 • x, ⟨⟨b.1, ⟨b, hbM', rfl⟩⟩, rfl⟩,
          ⟨⟨a.1, ⟨a, haM, rfl⟩⟩, by change a.1 • (b.1 • x) = (a.1 * b.1) • x; rw [mul_smul]⟩⟩
      exact ((hM'_orb x).biUnion fun y _ ↦ hK_max_orb y).subset hsub
    let L₁ : Subgroup Q := J.map π
    have hL₁_comap : L₁.comap π = J := by
      ext n
      simp only [Subgroup.mem_comap, L₁, Subgroup.mem_map]
      constructor
      · rintro ⟨a, haJ, han⟩
        have hrel : a⁻¹ * n ∈ K_N := QuotientGroup.eq.mp han
        have hmem : a⁻¹ * n ∈ J := (hK_le_M.trans le_sup_left) hrel
        simpa using mul_mem haJ hmem
      · intro hn; exact ⟨n, hn, rfl⟩
    have hL₁_norm : L₁.Normal :=
      hJ_norm.map π (QuotientGroup.mk'_surjective K_N)
    have hL₁_mem : L₁ ∈ 𝒮 := ⟨hL₁_norm, fun x ↦ hL₁_comap.symm ▸ hJ_orb x⟩
    have hL₀_le_L₁ : L₀ ≤ L₁ := by
      intro q hq
      obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective K_N q
      exact ⟨n, (le_sup_left : M ≤ J) hq, rfl⟩
    have hL₁_eq : L₁ = L₀ := (hL₀_max.eq_of_le hL₁_mem hL₀_le_L₁).symm
    have hJ_eq : J = M := by
      rw [← hL₁_comap, hL₁_eq]
    have hM'_le : M' ≤ M := hJ_eq ▸ le_sup_right
    exact ⟨τ m, hM'_le ⟨m, hmM, rfl⟩, rfl⟩
  have hsub_eq : K_max.subgroupOf N = M :=
    Subgroup.comap_map_eq_self_of_injective Subtype.val_injective M
  let proj : Q →* N ⧸ K_max.subgroupOf N :=
    QuotientGroup.lift K_N (QuotientGroup.mk' (K_max.subgroupOf N)) fun n hn ↦
      (QuotientGroup.eq_one_iff n).mpr (hsub_eq.symm ▸ hK_le_M hn)
  have hproj_surj : Function.Surjective proj := fun q ↦ by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk n, rfl⟩
  exact ⟨K_max, hK_max_norm, hK_max_le, hK_N_le, hK_max_orb,
    Group.fg_of_surjective hproj_surj,
    Group.isVirtuallyNilpotent_of_surjective proj hproj_surj hvn⟩

end MaximalFiniteOrbit

/-! ### 3. Wolf Eigenvalue Bound, Kronecker, and Semidirect Cyclic Nilpotency -/


section SemidirectCyclicNilpotent

/-- An integer matrix with `M * M_inv = 1` whose complex characteristic roots all have norm `≤ 1`
has a positive power `q ≥ 1` with `(M ^ q - 1) ^ r = 0` (Kronecker's theorem). -/
theorem exists_unipotent_pow_of_roots_norm_le_one {r : ℕ} (M M_inv : Matrix (Fin r) (Fin r) ℤ)
    (hMinv : M * M_inv = 1)
    (hroot : ∀ z : ℂ, Polynomial.IsRoot (M.charpoly.map (Int.castRingHom ℂ)) z → ‖z‖ ≤ 1) :
    ∃ q : ℕ, 0 < q ∧ (M ^ q - 1) ^ r = 0 := by
  classical
  let pZ : Polynomial ℤ := M.charpoly
  let pC : Polynomial ℂ := pZ.map (Int.castRingHom ℂ)
  have hmonicZ : pZ.Monic := Matrix.charpoly_monic M
  have hmonicC : pC.Monic := hmonicZ.map (Int.castRingHom ℂ)
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have h1 : (M * M_inv).det = (1 : Matrix (Fin r) (Fin r) ℤ).det := congrArg Matrix.det hMinv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hroot_pow : ∀ z : ℂ, z ∈ pC.roots → ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
    intro z hz_mem
    have hz_root : Polynomial.IsRoot pC z :=
      (Polynomial.mem_roots hmonicC.ne_zero).mp hz_mem
    have hz_ne : z ≠ 0 := by
      intro hz0
      have h0 : pC.coeff 0 = 0 := by
        calc pC.coeff 0 = pC.eval 0 := Polynomial.coeff_zero_eq_eval_zero pC
          _ = pC.eval z := by rw [hz0]
          _ = 0 := hz_root
      have hZ0 : pZ.coeff 0 = 0 := by
        have : (pZ.coeff 0 : ℂ) = 0 := by simpa [pC] using h0
        exact_mod_cast this
      have hdet0 : M.det = 0 := by
        rw [Matrix.det_eq_sign_charpoly_coeff M]
        simp [pZ, hZ0]
      exact hdet_ne hdet0
    have hz_int : IsIntegral ℤ z := by
      refine ⟨pZ, hmonicZ, ?_⟩
      simpa [pC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz_root
    let K := ℚ⟮z⟯
    let _ : NumberField K :=
      { to_charZero := ℚ⟮z⟯.charZero
        to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hz_int.tower_top }
    let y : K := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
    have hy_ne : y ≠ 0 := fun h ↦ hz_ne (congrArg Subtype.val h)
    have hy_int : IsIntegral ℤ y := by
      refine ⟨pZ, hmonicZ, ?_⟩
      apply Subtype.ext
      have hmap : algebraMap K ℂ (Polynomial.aeval y pZ) = Polynomial.aeval z pZ := by
        have hcomp := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ) y pZ
        simpa [y] using hcomp.symm
      rw [show (0 : K).1 = (0 : ℂ) from rfl]
      change algebraMap K ℂ (Polynomial.aeval y pZ) = 0
      rw [hmap]
      simpa [pC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz_root
    have hphi_le : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ 1 := fun φ ↦ by
      apply hroot (φ y)
      rw [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
      have H : ∀ ψ : K →+* ℂ, ψ (Polynomial.aeval y pZ) = Polynomial.eval₂ (Int.castRingHom ℂ)
          (ψ y) pZ := fun ψ ↦ by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      have hzero_K : Polynomial.aeval y pZ = 0 := by
        apply FaithfulSMul.algebraMap_injective K ℂ
        rw [map_zero]
        have hcomp := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ) y pZ
        change (IsScalarTower.toAlgHom ℤ K ℂ) (Polynomial.aeval y pZ) = 0
        rw [← hcomp]
        simpa [pC, y, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz_root
      rw [← H φ, hzero_K, map_zero]
    obtain ⟨n, hn_pos, hy_pow⟩ :=
      NumberField.Embeddings.pow_eq_one_of_norm_le_one (x := y) K ℂ hy_ne hy_int hphi_le
    exact ⟨n, hn_pos, by simpa [y] using congrArg Subtype.val hy_pow⟩
  choose n_root hn_pos hn_pow using hroot_pow
  let S_roots : Finset ℂ := pC.roots.toFinset
  let q : ℕ := ∏ z ∈ S_roots, if hz : z ∈ pC.roots then n_root z hz else 1
  have hq_pos : 0 < q := by
    refine Finset.prod_pos fun z _ ↦ ?_
    by_cases hz : z ∈ pC.roots
    · simp only [hz, ↓reduceDIte]; exact hn_pos z hz
    · simp only [hz, ↓reduceDIte]; exact Nat.one_pos
  have hall_pow : ∀ z ∈ pC.roots, z ^ q = 1 := fun z hz ↦ by
    have hzS : z ∈ S_roots := Multiset.mem_toFinset.mpr hz
    have hdvd : n_root z hz ∣ q := by
      have h1 := Finset.dvd_prod_of_mem
        (fun w ↦ if hw : w ∈ pC.roots then n_root w hw else 1) hzS
      simpa only [hz, ↓reduceDIte] using h1
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul, hn_pow z hz, one_pow]
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hprod_eq : pC = (pC.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hsplits.eq_prod_roots_of_monic hmonicC
  have hcard_eq : pC.roots.card = r := by
    rw [← hsplits.natDegree_eq_card_roots]
    have hdegC : pC.natDegree = pZ.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int _
    rw [hdegC, Matrix.charpoly_natDegree_eq_dim M, Fintype.card_fin]
  have hdvd_mult : ∀ (s : Multiset ℂ), (∀ a ∈ s, a ^ q = 1) →
      (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod ∣ (Polynomial.X ^ q - 1) ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | @cons a s ih =>
      intro hall
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      have ha : Polynomial.X - Polynomial.C a ∣ Polynomial.X ^ q - 1 := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        simp [hall a (Multiset.mem_cons_self a s)]
      exact mul_dvd_mul ha (ih fun b hb ↦ hall b (Multiset.mem_cons_of_mem hb))
  have hpC_dvd : pC ∣ (Polynomial.X ^ q - 1) ^ r := by
    rw [hprod_eq, ← hcard_eq]
    exact hdvd_mult pC.roots hall_pow
  rcases hpC_dvd with ⟨g, hg⟩
  let MC : Matrix (Fin r) (Fin r) ℂ := M.map (Int.castRingHom ℂ)
  have hpC_eq_MC : pC = MC.charpoly := (Matrix.charpoly_map M (Int.castRingHom ℂ)).symm
  have haeval : (MC ^ q - 1) ^ r = 0 := by
    have h1 : Polynomial.aeval MC (((Polynomial.X ^ q - 1 : ℂ[X]) ^ r)) = 0 := by
      rw [hg, map_mul, hpC_eq_MC, Matrix.aeval_self_charpoly MC, zero_mul]
    simpa [map_pow, map_sub, map_one, Polynomial.aeval_X] using h1
  refine ⟨q, hq_pos, ?_⟩
  ext i j
  have hij := congrFun (congrFun haeval i) j
  have hcast : (((M ^ q - 1) ^ r).map (Int.castRingHom ℂ)) = (MC ^ q - 1) ^ r := by
    have hhom : (Int.castRingHom ℂ).mapMatrix ((M ^ q - 1) ^ r) =
        ((Int.castRingHom ℂ).mapMatrix M ^ q - 1) ^ r := by
      simp [map_pow, map_sub, map_one]
    exact hhom
  rw [← hcast] at hij
  simpa [Matrix.map_apply] using hij


/-- Helper: finite-sum upper bound `∑ j ∈ filter (< j₀), a (j : ℕ) ≤ ∑ i ∈ range j₀, a i`. -/
private lemma sum_fin_lt_le_range {m : ℕ} (j₀ : Fin m) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (j₀ : ℕ)), a (j : ℕ) ≤
      ∑ i ∈ Finset.range (j₀ : ℕ), a i := by
  let S := Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (j₀ : ℕ))
  have hsub : S.image (fun j : Fin m ↦ (j : ℕ)) ⊆ Finset.range (j₀ : ℕ) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have hinj : Set.InjOn (fun j : Fin m ↦ (j : ℕ)) (S : Set (Fin m)) := fun _ _ _ _ h ↦ Fin.ext h
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ha i

/-- Geometric sum bound: if `3 ≤ x` then `∑ i ∈ range n, x ^ i < x ^ n`. -/
private lemma geom_sum_lt_pow_of_three_le {x : ℝ} (hx : 3 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i < x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hx_nn : 0 ≤ x ^ n := pow_nonneg (by linarith) n
    nlinarith

/-- Power difference divisibility in a matrix ring: if `(A - 1) ^ r = 0` and `q ∣ Q`, then
`(M ^ Q - 1) ^ r = 0` where `A = M ^ q`. -/
theorem matrix_pow_sub_one_pow_eq_zero_of_dvd {r q Q : ℕ}
    (M : Matrix (Fin r) (Fin r) ℤ) (hA : (M ^ q - 1) ^ r = 0) (hdvd : q ∣ Q) :
    (M ^ Q - 1) ^ r = 0 := by
  rcases hdvd with ⟨a, rfl⟩
  rw [pow_mul]
  let A : Matrix (Fin r) (Fin r) ℤ := M ^ q
  let B : Matrix (Fin r) (Fin r) ℤ := ∑ i ∈ Finset.range a, A ^ i
  have hfac : A ^ a - 1 = (A - 1) * B := by
    dsimp only [B]
    rw [mul_sum]
    have htele : ∑ i ∈ Finset.range a, (A - 1) * A ^ i =
        ∑ i ∈ Finset.range a, (A ^ (i + 1) - A ^ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_mul, one_mul, pow_succ']
    rw [htele, Finset.sum_range_sub (fun i ↦ A ^ i) a, pow_zero]
  have hcomm : Commute (A - 1) B := by
    change (A - 1) * B = B * (A - 1)
    dsimp only [B]
    rw [mul_sum, sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_mul, mul_sub, one_mul, mul_one, ← pow_succ', ← pow_succ]
  rw [hfac, hcomm.mul_pow, hA, zero_mul]

/-- A `GL(r, ℤ)` matrix action on a lower central factor of a weakly polynomial group `Γ₁` cannot
have any complex eigenvalue of modulus `> 1` (Wolf's exponential growth argument). -/
theorem norm_le_one_of_root_charpoly_of_weaklyPolynomial
    {Γ₁ : Type*} [Group Γ₁] {S₁ : Set Γ₁} (hS₁ : Group.IsFiniteSymmGenSet S₁)
    (hweak₁ : Group.HasWeaklyPolynomialGrowthSet S₁)
    (N₁ : Subgroup Γ₁) [hN₁ : N₁.Normal] (t₁ : Γ₁) (k r : ℕ)
    (M : Matrix (Fin r) (Fin r) ℤ)
    (pL : ↥(Group.lowerCentralSeriesOne N₁ k) → (Fin r → ℤ))
    (hpL_one : pL 1 = 0)
    (hpL_mul : ∀ x y, pL (x * y) = pL x + pL y)
    (hpL_conj : ∀ (x : ↥(Group.lowerCentralSeriesOne N₁ k)),
      ∀ (x' : ↥(Group.lowerCentralSeriesOne N₁ k)),
        (x'.1 : Γ₁) = t₁ * x.1.1 * t₁⁻¹ → pL x' = M *ᵥ pL x)
    (hpL_basis : ∀ i : Fin r, ∃ b : ↥(Group.lowerCentralSeriesOne N₁ k),
      pL b = Pi.single i (1 : ℤ))
    (z : ℂ) (hz : Polynomial.IsRoot (M.charpoly.map (Int.castRingHom ℂ)) z) :
    ‖z‖ ≤ 1 := by
  classical
  by_contra hgt
  push Not at hgt
  let MC : Matrix (Fin r) (Fin r) ℂ := M.map (Int.castRingHom ℂ)
  have hdet0 : (Matrix.scalar (Fin r) z - MCᵀ).det = 0 := by
    have h1 : (Matrix.scalar (Fin r) z - MC).det = 0 := by
      rw [← Matrix.eval_charpoly MC z, Matrix.charpoly_map M (Int.castRingHom ℂ)]
      exact hz
    have htr : (Matrix.scalar (Fin r) z - MC)ᵀ = Matrix.scalar (Fin r) z - MCᵀ := by
      ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [← htr, Matrix.det_transpose]
    exact h1
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hw_eig : MCᵀ *ᵥ w = z • w := by
    have h1 : (Matrix.scalar (Fin r) z) *ᵥ w - MCᵀ *ᵥ w = 0 := by
      simpa [Matrix.sub_mulVec] using hw_eq
    have h2 : (Matrix.scalar (Fin r) z) *ᵥ w = z • w := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal]
    rw [h2, sub_eq_zero] at h1
    exact h1.symm
  have hex_i₀ : ∃ i₀ : Fin r, w i₀ ≠ 0 := by
    by_contra! h0; exact hw_ne (funext h0)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  obtain ⟨b, hb_pL⟩ := hpL_basis i₀
  have hdot_step : ∀ v : Fin r → ℤ,
      dotProduct w (fun i ↦ ((M *ᵥ v) i : ℂ)) = z * dotProduct w (fun i ↦ (v i : ℂ)) := by
    intro v
    have h1 : (fun i ↦ ((M *ᵥ v) i : ℂ)) = MC *ᵥ (fun i ↦ (v i : ℂ)) := by
      ext i; simp [MC, Matrix.mulVec, dotProduct]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw_eig,
      smul_dotProduct, smul_eq_mul]
  have hdot_pow : ∀ (q : ℕ) (v : Fin r → ℤ),
      dotProduct w (fun i ↦ (((M ^ q) *ᵥ v) i : ℂ)) =
        z ^ q * dotProduct w (fun i ↦ (v i : ℂ)) := by
    intro q
    induction q with
    | zero => intro v; simp
    | succ q ih =>
      intro v
      rw [pow_succ', ← Matrix.mulVec_mulVec, hdot_step, ih, pow_succ', mul_assoc]
  obtain ⟨q, hq_ge1, hq_ge3⟩ : ∃ q : ℕ, 1 ≤ q ∧ (3 : ℝ) ≤ ‖z‖ ^ q := by
    have ht := Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt) 3
    obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.mp ht
    exact ⟨max 1 q₀, le_max_left _ _, hq₀ _ (le_max_right _ _)⟩
  let ζ : ℂ := z ^ q
  have hζ_norm : (3 : ℝ) ≤ ‖ζ‖ := by simpa [ζ] using hq_ge3
  let s : Γ₁ := t₁ ^ q
  let b₁ : Γ₁ := b.1.1
  let τ : N₁ ≃* N₁ :=
    { toFun := fun n ↦ ⟨t₁ * n.1 * t₁⁻¹, hN₁.conj_mem n.1 n.2 t₁⟩
      invFun := fun n ↦ ⟨t₁⁻¹ * n.1 * t₁, by simpa [inv_inv] using hN₁.conj_mem n.1 n.2 t₁⁻¹⟩
      left_inv := fun n ↦ Subtype.ext (by group)
      right_inv := fun n ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  let τk : ↥(Group.lowerCentralSeriesOne N₁ k) ≃* ↥(Group.lowerCentralSeriesOne N₁ k) :=
    PaperLib.Group.lowerCentralSubgroupEquiv τ k
  have hτk_val : ∀ x, ((τk x).1 : Γ₁) = t₁ * x.1.1 * t₁⁻¹ := fun _ ↦ rfl
  have hτk_pow_val : ∀ (n : ℕ) (x : ↥(Group.lowerCentralSeriesOne N₁ k)),
      (((τk ^ n) x).1 : Γ₁) = t₁ ^ n * x.1.1 * (t₁ ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ']
      change ((τk ((τk ^ n) x)).1 : Γ₁) = _
      rw [hτk_val, ih, pow_succ', _root_.mul_inv_rev]
      group
  have hpL_τk_pow : ∀ (n : ℕ) (x : ↥(Group.lowerCentralSeriesOne N₁ k)),
      pL ((τk ^ n) x) = M ^ n *ᵥ pL x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ']
      change pL (τk ((τk ^ n) x)) = _
      rw [hpL_conj ((τk ^ n) x) (τk ((τk ^ n) x)) rfl, ih, pow_succ', Matrix.mulVec_mulVec]
  let P : (m : ℕ) → (Fin m → Bool) → ↥(Group.lowerCentralSeriesOne N₁ k) :=
    Nat.rec (fun _ ↦ 1) fun m rec ε ↦
      (if ε 0 then b else 1) * (τk ^ q) (rec fun j ↦ ε j.succ)
  have hP_dot : ∀ (m : ℕ) (ε : Fin m → Bool),
      dotProduct w (fun i ↦ (pL (P m ε) i : ℂ)) =
        (∑ j : Fin m, (if ε j then (1 : ℂ) else 0) * ζ ^ (j : ℕ)) * w i₀ := by
    intro m
    induction m with
    | zero =>
      intro ε
      change dotProduct w (fun i ↦ (pL 1 i : ℂ)) = _
      simp [hpL_one, dotProduct]
    | succ m ih =>
      intro ε
      change dotProduct w (fun i ↦ (pL ((if ε 0 then b else 1) *
        (τk ^ q) (P m fun j ↦ ε j.succ)) i : ℂ)) = _
      rw [hpL_mul, hpL_τk_pow]
      have hsum_add : (fun i ↦ (((pL (if ε 0 then b else 1) +
            M ^ q *ᵥ pL (P m fun j ↦ ε j.succ)) i : ℤ) : ℂ)) =
          (fun i ↦ (pL (if ε 0 then b else 1) i : ℂ)) +
          (fun i ↦ (((M ^ q *ᵥ pL (P m fun j ↦ ε j.succ)) i : ℤ) : ℂ)) := by
        ext i; simp
      rw [hsum_add, dotProduct_add, hdot_pow, ih]
      have hhead : dotProduct w (fun i ↦ (pL (if ε 0 then b else 1) i : ℂ)) =
          (if ε 0 then (1 : ℂ) else 0) * w i₀ := by
        cases h0 : ε 0
        · simp [hpL_one, dotProduct]
        · simp [hb_pL, dotProduct, Pi.single_apply]
      rw [hhead, Fin.sum_univ_succ, add_mul]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ζ]
      congr 1
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hP_inj : ∀ m : ℕ, Function.Injective (fun ε : Fin m → Bool ↦ (P m ε).1.1) := by
    intro m ε₁ ε₂ hEq
    by_contra hne
    have hPeq : P m ε₁ = P m ε₂ := Subtype.ext (Subtype.ext hEq)
    have hdiff_set : (Finset.univ.filter fun j : Fin m ↦ ε₁ j ≠ ε₂ j).Nonempty := by
      by_contra hne'
      rw [Finset.not_nonempty_iff_eq_empty] at hne'
      apply hne; ext j
      have hj : j ∉ Finset.univ.filter (fun j : Fin m ↦ ε₁ j ≠ ε₂ j) := by
        rw [hne']; exact Finset.notMem_empty j
      simpa using hj
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image
      (Finset.univ.filter fun j : Fin m ↦ ε₁ j ≠ ε₂ j) (fun j : Fin m ↦ (j : ℕ)) hdiff_set
    have hj₀_ne : ε₁ j₀ ≠ ε₂ j₀ := (Finset.mem_filter.mp hj₀_mem).2
    let c : Fin m → ℂ := fun j ↦ (if ε₁ j then (1 : ℂ) else 0) - (if ε₂ j then (1 : ℂ) else 0)
    have hsum0 : ∑ j : Fin m, c j * ζ ^ (j : ℕ) = 0 := by
      have hd1 := hP_dot m ε₁
      have hd2 := hP_dot m ε₂
      rw [hPeq] at hd1
      have hmul0 : (∑ j : Fin m, c j * ζ ^ (j : ℕ)) * w i₀ = 0 := by
        have hsub : (∑ j : Fin m, (if ε₁ j then (1 : ℂ) else 0) * ζ ^ (j : ℕ)) -
            (∑ j : Fin m, (if ε₂ j then (1 : ℂ) else 0) * ζ ^ (j : ℕ)) =
            ∑ j : Fin m, c j * ζ ^ (j : ℕ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
        rw [← hsub, sub_mul, ← hd1, ← hd2, sub_self]
      exact (mul_eq_zero.mp hmul0).resolve_right hi₀
    have hc_j₀ : ‖c j₀‖ = 1 := by
      cases h1 : ε₁ j₀ <;> cases h2 : ε₂ j₀ <;> simp_all [c]
    have hc_le : ∀ j : Fin m, ‖c j‖ ≤ 1 := fun j ↦ by
      cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp [c, h1, h2]
    have hsplit : c j₀ * ζ ^ (j₀ : ℕ) = - ∑ j ∈ Finset.univ.erase j₀, c j * ζ ^ (j : ℕ) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ c j * ζ ^ (j : ℕ))
        (Finset.mem_univ j₀)
      rw [hsum0] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hnorm_ge : ‖ζ‖ ^ (j₀ : ℕ) ≤ ∑ j ∈ Finset.univ.erase j₀, ‖c j * ζ ^ (j : ℕ)‖ := by
      have h1 : ‖c j₀ * ζ ^ (j₀ : ℕ)‖ = ‖ζ‖ ^ (j₀ : ℕ) := by
        rw [norm_mul, hc_j₀, one_mul, norm_pow]
      rw [← h1, hsplit, norm_neg]
      exact norm_sum_le _ _
    have hnorm_lt : ∑ j ∈ Finset.univ.erase j₀, ‖c j * ζ ^ (j : ℕ)‖ < ‖ζ‖ ^ (j₀ : ℕ) := by
      have hsub_lt : ∑ j ∈ Finset.univ.erase j₀, ‖c j * ζ ^ (j : ℕ)‖ ≤
          ∑ i ∈ Finset.range (j₀ : ℕ), ‖ζ‖ ^ i := by
        have hstep1 : ∑ j ∈ Finset.univ.erase j₀, ‖c j * ζ ^ (j : ℕ)‖ =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (j₀ : ℕ)),
              ‖c j * ζ ^ (j : ℕ)‖ := by
          symm
          refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)
          · intro j hj
            have hlt : (j : ℕ) < (j₀ : ℕ) := (Finset.mem_filter.mp hj).2
            exact Finset.mem_erase.mpr ⟨fun h ↦ by omega, Finset.mem_univ j⟩
          · intro j hj
            rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hj
            have hge : (j₀ : ℕ) ≤ (j : ℕ) := by
              have hnot : ¬ (j : ℕ) < (j₀ : ℕ) := fun hlt ↦ hj.2 ⟨Finset.mem_univ j, hlt⟩
              omega
            have hgt' : (j₀ : ℕ) < (j : ℕ) := lt_of_le_of_ne hge (fun h ↦ hj.1.1 (Fin.ext h.symm))
            have heq_ε : ε₁ j = ε₂ j := by
              by_contra hne_j
              have hle := hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩)
              omega
            simp [c, heq_ε]
        rw [hstep1]
        have hle_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (j₀ : ℕ)),
              ‖c j * ζ ^ (j : ℕ)‖ ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (j₀ : ℕ)),
              ‖ζ‖ ^ (j : ℕ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg ζ) _) (hc_le j)
        exact hle_sum.trans (sum_fin_lt_le_range j₀ (fun i ↦ ‖ζ‖ ^ i) fun i ↦
          pow_nonneg (norm_nonneg ζ) i)
      exact lt_of_le_of_lt hsub_lt (geom_sum_lt_pow_of_three_le hζ_norm (j₀ : ℕ))
    linarith
  have hP_word : ∀ (m : ℕ) (ε : Fin m → Bool),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ m' ε', (P m' ε').1.1 ∈ S₁ ^ (3 * L₀ * m') := by
    intro _ _
    obtain ⟨Lb, hLb⟩ := hS₁.exists_mem_cayleyBall b₁
    obtain ⟨Ls, hLs⟩ := hS₁.exists_mem_cayleyBall s
    let L₀ : ℕ := max 1 (max Lb Ls)
    have hL₀_ge1 : 1 ≤ L₀ := le_max_left _ _
    have hb_in : b₁ ∈ S₁ ^ L₀ :=
      Set.pow_subset_pow_right hS₁.one_mem (le_trans (le_max_left _ _) (le_max_right _ _))
        (Group.cayleyBall_def S₁ Lb ▸ hLb)
    have hs_in : s ∈ S₁ ^ L₀ :=
      Set.pow_subset_pow_right hS₁.one_mem (le_trans (le_max_right _ _) (le_max_right _ _))
        (Group.cayleyBall_def S₁ Ls ▸ hLs)
    have hsinv_in : s⁻¹ ∈ S₁ ^ L₀ := by
      have hpow_inv : ∀ n : ℕ, (S₁ ^ n)⁻¹ = S₁ ^ n := fun n ↦ by
        induction n with
        | zero => simp [pow_zero]
        | succ n ih =>
          calc (S₁ ^ (n + 1))⁻¹ = (S₁ ^ n * S₁)⁻¹ := by rw [pow_succ]
            _ = S₁⁻¹ * (S₁ ^ n)⁻¹ := by
              ext x; simp only [Set.mem_inv, Set.mem_mul]
              constructor
              · rintro ⟨a, ha, b, hb, h⟩
                exact ⟨b⁻¹, Set.inv_mem_inv.mpr hb, a⁻¹, Set.inv_mem_inv.mpr ha,
                  by rw [← _root_.mul_inv_rev, h, inv_inv]⟩
              · rintro ⟨b, hb, a, ha, rfl⟩
                exact ⟨a⁻¹, ha, b⁻¹, hb, (_root_.mul_inv_rev b a).symm⟩
            _ = S₁ * S₁ ^ n := by rw [hS₁.inv_eq_self, ih]
            _ = S₁ ^ (n + 1) := (pow_succ' S₁ n).symm
      exact hpow_inv L₀ ▸ Set.inv_mem_inv.mpr hs_in
    have hprod_mem : ∀ m' (ε' : Fin m' → Bool), (P m' ε').1.1 * s ^ m' ∈ S₁ ^ (2 * L₀ * m') := by
      intro m'
      induction m' with
      | zero =>
        intro ε'
        simp only [pow_zero, mul_zero, mul_one]
        change (1 : Γ₁) ∈ (1 : Set Γ₁)
        exact Set.mem_one.mpr rfl
      | succ m' ih =>
        intro ε'
        have hfactor : (P (m' + 1) ε').1.1 * s ^ (m' + 1) =
            ((if ε' 0 then b₁ else 1) * s) * ((P m' fun j ↦ ε' j.succ).1.1 * s ^ m') := by
          have hif : ((if ε' 0 then b else 1).1 : Γ₁) = if ε' 0 then b₁ else 1 := by
            cases ε' 0 <;> rfl
          change ((if ε' 0 then b else 1).1 : Γ₁) * (((τk ^ q) (P m' fun j ↦ ε' j.succ)).1 : Γ₁) *
            s ^ (m' + 1) = _
          rw [hif, hτk_pow_val, pow_succ']
          dsimp only [s]
          group
        rw [hfactor, show 2 * L₀ * (m' + 1) = (L₀ + L₀) + 2 * L₀ * m' by ring, pow_add, pow_add]
        have hhead : (if ε' 0 then b₁ else 1) ∈ S₁ ^ L₀ := by
          cases ε' 0
          · simpa using Set.one_mem_pow hS₁.one_mem
          · simpa using hb_in
        exact Set.mul_mem_mul (Set.mul_mem_mul hhead hs_in) (ih _)
    have hsinv_pow : ∀ n : ℕ, (s⁻¹) ^ n ∈ S₁ ^ (L₀ * n) := fun n ↦ by
      induction n with
      | zero => simp [pow_zero]
      | succ n ih =>
        rw [pow_succ, show L₀ * (n + 1) = L₀ * n + L₀ by ring, pow_add]
        exact Set.mul_mem_mul ih hsinv_in
    refine ⟨L₀, hL₀_ge1, fun m' ε' ↦ ?_⟩
    have heq : (P m' ε').1.1 = ((P m' ε').1.1 * s ^ m') * (s⁻¹) ^ m' := by
      rw [mul_assoc, inv_pow s m', mul_inv_cancel, mul_one]
    rw [heq, show 3 * L₀ * m' = 2 * L₀ * m' + L₀ * m' by ring, pow_add]
    exact Set.mul_mem_mul (hprod_mem m' ε') (hsinv_pow m')
  obtain ⟨L₀, hL₀_ge1, hP_ball⟩ := hP_word 0 (fun j ↦ j.elim0)
  obtain ⟨C, hC, d, hd, u, hu_mono, hu_pos, hbound⟩ := hweak₁
  let D : ℕ := Nat.ceil d
  let m : ℕ → ℕ := fun n ↦ u n / (3 * L₀)
  have hm_tendsto : Filter.Tendsto m Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hu_mono.tendsto_atTop (3 * L₀ * M))
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 3 * L₀)).mpr (by linarith [hN₀ n hn])
  have hlim0 : Filter.Tendsto (fun n ↦ ((m n : ℝ) ^ D / (2 : ℝ) ^ (m n)))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)).comp hm_tendsto
  have hC_pos : 0 < C * (6 * (L₀ : ℝ)) ^ d := by positivity
  obtain ⟨N₁_idx, hN₁_idx⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp hm_tendsto 1).and
      (hlim0.eventually (gt_mem_nhds (inv_pos.mpr hC_pos))))
  have hm1 : 1 ≤ m N₁_idx := (hN₁_idx N₁_idx le_rfl).1
  have hratio_lt : ((m N₁_idx : ℝ) ^ D / (2 : ℝ) ^ (m N₁_idx)) < (C * (6 * (L₀ : ℝ)) ^ d)⁻¹ :=
    (hN₁_idx N₁_idx le_rfl).2
  have hsub_u : Set.range (fun ε : Fin (m N₁_idx) → Bool ↦ (P (m N₁_idx) ε).1.1) ⊆
      S₁ ^ (u N₁_idx) := by
    rintro _ ⟨ε, rfl⟩
    exact Set.pow_subset_pow_right hS₁.one_mem (Nat.mul_div_le (u N₁_idx) (3 * L₀))
      (hP_ball (m N₁_idx) ε)
  have hcard_ge : 2 ^ (m N₁_idx) ≤ (S₁ ^ (u N₁_idx)).ncard := by
    have hfin_u : (S₁ ^ (u N₁_idx)).Finite := by
      rw [← Group.cayleyBall_def]; exact Group.finite_cayleyBall hS₁.finite _
    have h1 := Set.ncard_le_ncard hsub_u hfin_u
    rw [← Set.image_univ, Set.ncard_image_of_injective _ (hP_inj (m N₁_idx)),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at h1
    exact h1
  have hu_le : (u N₁_idx : ℝ) ≤ 6 * (L₀ : ℝ) * (m N₁_idx : ℝ) := by
    have hdiv_lt : u N₁_idx < 3 * L₀ * (m N₁_idx + 1) := by
      have := Nat.lt_mul_div_succ (u N₁_idx) (by omega : 0 < 3 * L₀)
      simpa [m, mul_comm] using this
    have hnat : u N₁_idx ≤ 6 * L₀ * m N₁_idx := by nlinarith
    exact_mod_cast hnat
  have h2m_le : ((2 : ℝ) ^ (m N₁_idx)) ≤ C * (6 * (L₀ : ℝ)) ^ d * (m N₁_idx : ℝ) ^ D := by
    have h1 : ((2 : ℝ) ^ (m N₁_idx)) ≤ ((S₁ ^ (u N₁_idx)).ncard : ℝ) := by exact_mod_cast hcard_ge
    have h2 : ((S₁ ^ (u N₁_idx)).ncard : ℝ) ≤ C * (u N₁_idx : ℝ) ^ d := by
      simpa [Group.cayleyGrowth_def] using hbound N₁_idx
    have h3 : (u N₁_idx : ℝ) ^ d ≤ (6 * (L₀ : ℝ) * (m N₁_idx : ℝ)) ^ d :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hu_le hd
    have h4 : (6 * (L₀ : ℝ) * (m N₁_idx : ℝ)) ^ d =
        (6 * (L₀ : ℝ)) ^ d * (m N₁_idx : ℝ) ^ d :=
      Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
    have h5 : (m N₁_idx : ℝ) ^ d ≤ (m N₁_idx : ℝ) ^ D := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (Nat.le_ceil d)
    calc ((2 : ℝ) ^ (m N₁_idx)) ≤ C * (u N₁_idx : ℝ) ^ d := h1.trans h2
      _ ≤ C * ((6 * (L₀ : ℝ)) ^ d * (m N₁_idx : ℝ) ^ d) := by
          rw [← h4]; exact mul_le_mul_of_nonneg_left h3 hC.le
      _ ≤ C * ((6 * (L₀ : ℝ)) ^ d * (m N₁_idx : ℝ) ^ D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) hC.le
      _ = C * (6 * (L₀ : ℝ)) ^ d * (m N₁_idx : ℝ) ^ D := by ring
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m N₁_idx) := by positivity
  have h1_le : (C * (6 * (L₀ : ℝ)) ^ d)⁻¹ ≤ (m N₁_idx : ℝ) ^ D / (2 : ℝ) ^ (m N₁_idx) := by
    rw [le_div_iff₀ h2m_pos, inv_mul_le_iff₀ hC_pos]
    linarith
  linarith


end SemidirectCyclicNilpotent
