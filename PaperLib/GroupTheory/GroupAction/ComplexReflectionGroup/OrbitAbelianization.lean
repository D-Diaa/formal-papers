module

public import PaperLib.GroupTheory.ComplexReflectionGroup.RootReflection

import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Orbit-Scalar Subgroups, Commutator Reflection-Freeness, and Orbit Abelianization

Root-reflection and orbit-scalar subgroups, reflection-freeness of unitary commutator subgroups,
independent orbit abelianizations, covariant-intertwining criteria, and cyclic quotient coprimality.

## Main declarations

- `Group.isCyclic_pi_iff`, `Subgroup.commutatorSubgroup`, `Subgroup.detHom`,
  `Subgroup.detAbelianizationHom`, `ComplexReflectionGroup.rootReflectionSubgroup`,
  `ComplexReflectionGroup.orbitScalarSubgroup`, `ComplexReflectionGroup.orbitScalarHom`,
  `ComplexReflectionGroup.orbitScalarMulEquiv`,
  `ComplexReflectionGroup.isCyclic_orbitScalarSubgroup`,
  `ComplexReflectionGroup.isCyclic_rootReflectionSubgroup`: finite-product cyclicity, commutator and
  determinant homomorphisms, and cyclic orbit-scalar and root-reflection subgroups.
- `ComplexReflectionGroup.rootReflectionToAbelianization`,
  `ComplexReflectionGroup.orderOf_abelianization_of_mem_reflections`,
  `Subgroup.reflections_commutatorSubgroup_eq_empty`,
  `Subgroup.reflectionSubgroup_commutatorSubgroup_eq_bot`: injectivity into $G^{\mathrm{ab}}$ and
  reflection-freeness of $[G, G]$ for unitary subgroups.
- `ComplexReflectionGroup.subgroupOfOrbits`, `ComplexReflectionGroup.orbitProductToAbelianization`,
  `ComplexReflectionGroup.HasIndependentOrbitAbelianization`,
  `ComplexReflectionGroup.orbitProductMulEquivAbelianization`,
  `ComplexReflectionGroup.covariantFixSubgroup`, `ComplexReflectionGroup.orbitHomOfScalarChar`,
  `ComplexReflectionGroup.hasIndependentOrbitAbelianization_of_zpowers_scalarChar`,
  `ComplexReflectionGroup.isCyclic_abelianization_of_hasIndependentOrbitAbelianization_iff`:
  independent orbit abelianizations, covariant criteria, and cyclic quotient coprimality.
-/

@[expose] public section

namespace Group
section CyclicPi
private def piInsertMulEquiv {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]
    {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (∀ i : ↥(insert a s), G i.1) ≃* G a × (∀ j : s, G j.1) where
  toFun f := (f ⟨a, Finset.mem_insert_self a s⟩, fun j ↦ f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
  invFun p i := if h : i.1 = a then Eq.recOn h.symm p.1
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv f := by
    ext ⟨i, _⟩; by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv := by
    rintro ⟨x, g⟩; ext
    · simp
    · rename_i j; simp [show j.1 ≠ a from fun h ↦ ha (h ▸ j.2)]
  map_mul' _ _ := rfl

/-- A finite indexed direct product $\prod_{i \in \iota} G_i$ of finite cyclic groups is cyclic iff
the product of the factor cardinalities equals their least common multiple. -/
theorem isCyclic_pi_iff {ι : Type*} [Fintype ι] (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] [∀ i, IsCyclic (G i)] :
    IsCyclic (∀ i : ι, G i) ↔
      ∏ i : ι, Nat.card (G i) = Finset.univ.lcm fun i ↦ Nat.card (G i) := by
  classical
  have key : ∀ s : Finset ι,
      IsCyclic (∀ i : s, G i.1) ↔ ∏ i ∈ s, Nat.card (G i) = s.lcm fun i ↦ Nat.card (G i) := by
    intro s; induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.lcm_empty, iff_true]
      exact ⟨⟨1, fun x ↦ ⟨0, Subsingleton.elim _ x⟩⟩⟩
    | insert a s ha ih =>
      rw [(piInsertMulEquiv G ha).isCyclic, Group.isCyclic_prod_iff, Finset.prod_insert ha,
        Finset.lcm_insert]
      have hcyc_a : IsCyclic (G a) := inferInstance
      rw [show Nat.card (∀ j : s, G j.1) = ∏ j ∈ s, Nat.card (G j) by
        rw [Nat.card_pi, Finset.prod_coe_sort s fun j ↦ Nat.card (G j)], ih]
      set m := Nat.card (G a); set P := ∏ j ∈ s, Nat.card (G j)
      set L := s.lcm fun i ↦ Nat.card (G i)
      have hm : 0 < m := Nat.card_pos
      have hP : 0 < P := Finset.prod_pos fun _ _ ↦ Nat.card_pos
      have hLP : L ∣ P := Finset.lcm_dvd_iff.mpr fun j hj ↦ Finset.dvd_prod_of_mem _ hj
      change (IsCyclic (G a) ∧ P = L ∧ m.Coprime P) ↔ m * P = m.lcm L
      refine ⟨fun ⟨_, hPL, hcop⟩ ↦ ?_, fun heq ↦ ⟨hcyc_a, ?_⟩⟩
      · rw [hPL] at hcop ⊢; exact (Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr hcop))).symm
      · have hPL : P = L := Nat.mul_left_cancel hm
          (Nat.dvd_antisymm (heq ▸ Nat.lcm_dvd_mul m L) (Nat.mul_dvd_mul_left m hLP))
        refine ⟨hPL, ?_⟩; rw [hPL] at heq
        rcases Nat.lcm_eq_mul_iff.mp heq.symm with hm0 | hL0 | hcop
        · exact absurd hm0 hm.ne'
        · exact absurd (hPL.trans hL0) hP.ne'
        · exact hPL.symm ▸ hcop
  let e : (∀ i : (Finset.univ : Finset ι), G i.1) ≃* (∀ i : ι, G i) :=
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩, invFun := fun f i ↦ f i.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  rw [← e.isCyclic, key Finset.univ]
end CyclicPi
end Group

namespace Subgroup
section CommutatorSubgroup
variable {Γ : Type*} [Group Γ]
/-- The commutator subgroup $[G, G]$ of $G \le \Gamma$, embedded inside $\Gamma$ via `G.subtype`. -/
def commutatorSubgroup (G : Subgroup Γ) : Subgroup Γ := (_root_.commutator G).map G.subtype

theorem commutatorSubgroup_def (G : Subgroup Γ) :
    G.commutatorSubgroup = (_root_.commutator G).map G.subtype := rfl

@[simp, grind =] theorem mem_commutatorSubgroup_iff {G : Subgroup Γ} {x : Γ} :
    x ∈ G.commutatorSubgroup ↔ ∃ g : G, g ∈ _root_.commutator G ∧ (g : Γ) = x := mem_map

/-- The embedded commutator subgroup $G'$ is contained in $G$. -/
theorem commutatorSubgroup_le (G : Subgroup Γ) : G.commutatorSubgroup ≤ G := by
  rintro _ ⟨g, -, rfl⟩; exact g.2

/-- The embedded commutator subgroup $G'$ is normal in $G$. -/
theorem commutatorSubgroup_isNormalIn (G : Subgroup Γ) : G.commutatorSubgroup.IsNormalIn G := by
  rw [isNormalIn_iff]; refine ⟨G.commutatorSubgroup_le, fun g hgG y hy ↦ ?_⟩
  rcases mem_commutatorSubgroup_iff.mp hy with ⟨n, hn, rfl⟩
  exact mem_commutatorSubgroup_iff.mpr ⟨⟨g, hgG⟩ * n * ⟨g, hgG⟩⁻¹,
    (inferInstance : (_root_.commutator G).Normal).conj_mem n hn ⟨g, hgG⟩, rfl⟩

/-- `(commutator G).map G.subtype` agrees with the subgroup commutator `⁅G, G⁆` in `Subgroup Γ`. -/
theorem commutatorSubgroup_eq_commutator (G : Subgroup Γ) : G.commutatorSubgroup = ⁅G, G⁆ := by
  have htop : (⊤ : Subgroup G).map G.subtype = G := by ext; simp
  rw [commutatorSubgroup_def, _root_.commutator_def, map_commutator, htop]

@[simp] theorem commutatorSubgroup_bot : (⊥ : Subgroup Γ).commutatorSubgroup = ⊥ := by
  rw [commutatorSubgroup_eq_commutator, commutator_bot_left]
end CommutatorSubgroup
section DetHom
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
/-- Restriction $\det|_G : G \to K^\times$ of `LinearEquiv.det` to $G \le \mathrm{GL}_K(V)$. -/
noncomputable def detHom (G : Subgroup (V ≃ₗ[K] V)) : G →* Kˣ := LinearEquiv.det.comp G.subtype

theorem detHom_def (G : Subgroup (V ≃ₗ[K] V)) : G.detHom = LinearEquiv.det.comp G.subtype := rfl

@[simp, grind =] theorem detHom_apply (G : Subgroup (V ≃ₗ[K] V)) (g : G) :
    G.detHom g = LinearEquiv.det (g : V ≃ₗ[K] V) := rfl

/-- Character $\det_{\mathrm{ab}} : G^{\mathrm{ab}} \to K^\times$ induced by `G.detHom`. -/
noncomputable def detAbelianizationHom (G : Subgroup (V ≃ₗ[K] V)) : Group.Abelianization G →* Kˣ :=
  Group.Abelianization.lift G.detHom

theorem detAbelianizationHom_def (G : Subgroup (V ≃ₗ[K] V)) :
    G.detAbelianizationHom = Group.Abelianization.lift G.detHom := rfl

@[simp, grind =] theorem detAbelianizationHom_of (G : Subgroup (V ≃ₗ[K] V)) (g : G) :
    G.detAbelianizationHom (Group.Abelianization.of g) = LinearEquiv.det (g : V ≃ₗ[K] V) := by
  simp [detAbelianizationHom_def]

@[simp] theorem detAbelianizationHom_comp_of (G : Subgroup (V ≃ₗ[K] V)) :
    G.detAbelianizationHom.comp Group.Abelianization.of = G.detHom := by ext; simp
end DetHom
end Subgroup

namespace ComplexReflectionGroup
section RootReflectionSubgroupDivisionRing
variable {K V : Type*} [DivisionRing K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
/-- Root-reflection subgroup $R_{a, G} = \{g \in G \mid \exists \xi \in \mathrm{U}(K),\; g = r_{a,
\xi}\} \le \mathrm{GL}_K(V)$ along $a \in V$. -/
def rootReflectionSubgroup (G : Subgroup (V ≃ₗ[K] V)) (a : V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g : V ≃ₗ[K] V | g ∈ G ∧ ∃ ξ : unitary K, g = rootReflection a (Unitary.toUnits ξ)}
  one_mem' := ⟨G.one_mem, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨hg₁, ξ, rfl⟩ ⟨hg₂, η, rfl⟩
    exact ⟨G.mul_mem hg₁ hg₂, η * ξ, by rw [map_mul, rootReflection_mul]⟩
  inv_mem' := by
    rintro _ ⟨hg, ξ, rfl⟩; exact ⟨G.inv_mem hg, ξ⁻¹, by rw [map_inv, rootReflection_inv]⟩

theorem rootReflectionSubgroup_def (G : Subgroup (V ≃ₗ[K] V)) (a : V) :
    (rootReflectionSubgroup G a : Set (V ≃ₗ[K] V)) =
      {g : V ≃ₗ[K] V | g ∈ G ∧ ∃ ξ : unitary K, g = rootReflection a (Unitary.toUnits ξ)} := rfl

@[simp, grind =] theorem mem_rootReflectionSubgroup_iff {G : Subgroup (V ≃ₗ[K] V)} {a : V}
    {g : V ≃ₗ[K] V} : g ∈ rootReflectionSubgroup G a ↔
      g ∈ G ∧ ∃ ξ : unitary K, g = rootReflection a (Unitary.toUnits ξ) := Iff.rfl

/-- Every root-reflection subgroup $R_{a, G}$ is contained in $G$. -/
theorem rootReflectionSubgroup_le (G : Subgroup (V ≃ₗ[K] V)) (a : V) :
    rootReflectionSubgroup G a ≤ G := fun _ hg ↦ hg.1

/-- Monotonicity of `rootReflectionSubgroup` with respect to subgroup inclusion. -/
theorem rootReflectionSubgroup_mono {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G) (a : V) :
    rootReflectionSubgroup H a ≤ rootReflectionSubgroup G a := fun _ ⟨hgH, hξ⟩ ↦ ⟨h hgH, hξ⟩

@[simp] theorem rootReflectionSubgroup_zero (G : Subgroup (V ≃ₗ[K] V)) :
    rootReflectionSubgroup G (0 : V) = ⊥ := by
  refine eq_bot_iff.mpr ?_; rintro g ⟨-, ξ, rfl⟩; rw [rootReflection_zero, Subgroup.mem_bot]

@[simp] theorem rootReflectionSubgroup_bot (a : V) :
    rootReflectionSubgroup (⊥ : Subgroup (V ≃ₗ[K] V)) a = ⊥ :=
  eq_bot_iff.mpr (rootReflectionSubgroup_le ⊥ a)
end RootReflectionSubgroupDivisionRing
section OrbitScalarSubgroup
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
/-- Over a commutative star field $K$, any two elements of $R_{a, G}$ commute. -/
theorem commute_of_mem_rootReflectionSubgroup {G : Subgroup (V ≃ₗ[K] V)} {a : V}
    {g₁ g₂ : V ≃ₗ[K] V} (hg₁ : g₁ ∈ rootReflectionSubgroup G a)
    (hg₂ : g₂ ∈ rootReflectionSubgroup G a) : Commute g₁ g₂ := by
  rcases hg₁.2 with ⟨ξ, rfl⟩; rcases hg₂.2 with ⟨η, rfl⟩
  rw [Commute, SemiconjBy, rootReflection_mul_of_comm, rootReflection_mul_of_comm, mul_comm]

/-- Over a commutative star field $K$, the root-reflection subgroup $R_{a, G}$ is abelian. -/
instance instCommGroupRootReflectionSubgroup (G : Subgroup (V ≃ₗ[K] V)) (a : V) :
    CommGroup (rootReflectionSubgroup G a) where
  mul_comm x y := Subtype.ext (commute_of_mem_rootReflectionSubgroup x.2 y.2)

/-- Over a commutative star field $K$, every element of $R_{a, G}$ is unitary. -/
theorem isUnitary_of_mem_rootReflectionSubgroup {G : Subgroup (V ≃ₗ[K] V)} {a : V}
    {g : V ≃ₗ[K] V} (hg : g ∈ rootReflectionSubgroup G a) : g.IsUnitary := by
  rcases hg.2 with ⟨ξ, rfl⟩; exact isUnitary_rootReflection_of_comm a ξ

/-- Orbit-scalar subgroup $S_G(a) = \{\xi \in \mathrm{U}(K) \mid r_{a, \xi} \in G\} \le
\mathrm{U}(K)$ along $a \in V$. -/
noncomputable def orbitScalarSubgroup (G : Subgroup (V ≃ₗ[K] V)) (a : V) : Subgroup (unitary K) :=
  G.comap ((rootReflectionHom a).comp Unitary.toUnits)

theorem orbitScalarSubgroup_def (G : Subgroup (V ≃ₗ[K] V)) (a : V) :
    orbitScalarSubgroup G a = G.comap ((rootReflectionHom a).comp Unitary.toUnits) := rfl

@[simp, grind =] theorem mem_orbitScalarSubgroup_iff {G : Subgroup (V ≃ₗ[K] V)} {a : V}
    {ξ : unitary K} :
    ξ ∈ orbitScalarSubgroup G a ↔ rootReflection a (Unitary.toUnits ξ) ∈ G := Iff.rfl

/-- Monotonicity of `orbitScalarSubgroup` with respect to subgroup inclusion. -/
theorem orbitScalarSubgroup_mono {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G) (a : V) :
    orbitScalarSubgroup H a ≤ orbitScalarSubgroup G a := fun _ hξ ↦ h hξ

/-- Surjective homomorphism $\Phi_{G, a} : S_G(a) \to R_{a, G}$ sending $\xi \mapsto r_{a, \xi}$. -/
noncomputable def orbitScalarHom (G : Subgroup (V ≃ₗ[K] V)) (a : V) :
    orbitScalarSubgroup G a →* rootReflectionSubgroup G a where
  toFun ξ := ⟨rootReflection a (Unitary.toUnits ξ.1), ξ.2, ξ.1, rfl⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [rootReflection_mul_of_comm])

theorem orbitScalarHom_def (G : Subgroup (V ≃ₗ[K] V)) (a : V) (ξ : orbitScalarSubgroup G a) :
    orbitScalarHom G a ξ = ⟨rootReflection a (Unitary.toUnits ξ.1), ξ.2, ξ.1, rfl⟩ := rfl

@[simp, grind =] theorem coe_orbitScalarHom_apply (G : Subgroup (V ≃ₗ[K] V)) (a : V)
    (ξ : orbitScalarSubgroup G a) :
    (orbitScalarHom G a ξ : V ≃ₗ[K] V) = rootReflection a (Unitary.toUnits ξ.1) := rfl

/-- For every $a \in V$, $\Phi_{G, a} : S_G(a) \to R_{a, G}$ is surjective. -/
theorem surjective_orbitScalarHom (G : Subgroup (V ≃ₗ[K] V)) (a : V) :
    Function.Surjective (orbitScalarHom G a) := by rintro ⟨_, hrG, ξ, rfl⟩; exact ⟨⟨ξ, hrG⟩, rfl⟩

/-- Canonical isomorphism $\Phi_{G, a} : S_G(a) \simeq^* R_{a, G}$ along $a \neq 0$. -/
noncomputable def orbitScalarMulEquiv (G : Subgroup (V ≃ₗ[K] V)) {a : V} (ha : a ≠ 0) :
    orbitScalarSubgroup G a ≃* rootReflectionSubgroup G a :=
  MulEquiv.ofBijective (orbitScalarHom G a)
    ⟨fun _ _ h ↦ Subtype.ext <| Subtype.ext <| congr_arg Units.val <|
        rootReflection_injective ha (congr_arg Subtype.val h),
      surjective_orbitScalarHom G a⟩

theorem orbitScalarMulEquiv_def (G : Subgroup (V ≃ₗ[K] V)) {a : V} (ha : a ≠ 0) :
    (orbitScalarMulEquiv G ha).toMonoidHom = orbitScalarHom G a := rfl

@[simp, grind =] theorem orbitScalarMulEquiv_apply (G : Subgroup (V ≃ₗ[K] V)) {a : V} (ha : a ≠ 0)
    (ξ : orbitScalarSubgroup G a) :
    (orbitScalarMulEquiv G ha ξ : V ≃ₗ[K] V) = rootReflection a (Unitary.toUnits ξ.1) := rfl

@[simp, grind =] theorem orbitScalarMulEquiv_symm_apply (G : Subgroup (V ≃ₗ[K] V)) {a : V}
    (ha : a ≠ 0) (ξ : orbitScalarSubgroup G a) :
    (orbitScalarMulEquiv G ha).symm ⟨rootReflection a (Unitary.toUnits ξ.1), ξ.2, ξ.1, rfl⟩ = ξ :=
  (orbitScalarMulEquiv G ha).symm_apply_apply ξ

/-- Unitary orbit invariance: for every unitary element $g \in G$, $S_G(g(a)) = S_G(a)$. -/
theorem orbitScalarSubgroup_apply_eq {G : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}
    (hgG : g ∈ G) (hgU : g.IsUnitary) (a : V) :
    orbitScalarSubgroup G (g a) = orbitScalarSubgroup G a := by
  ext ξ; rw [mem_orbitScalarSubgroup_iff, mem_orbitScalarSubgroup_iff,
    ← conj_rootReflection hgU a (Unitary.toUnits ξ)]
  exact ⟨fun h ↦ by simpa [mul_assoc] using G.mul_mem (G.inv_mem hgG) (G.mul_mem h hgG),
    fun h ↦ G.mul_mem (G.mul_mem hgG h) (G.inv_mem hgG)⟩

/-- For $v \neq 0$ and $\xi \in \mathrm{U}(K) \setminus \{1\}$, $R_{v, \top}$ is nontrivial. -/
theorem nontrivial_rootReflectionSubgroup_top {v : V} (hv : v ≠ 0) {ξ : unitary K} (hξ : ξ ≠ 1) :
    Nontrivial (rootReflectionSubgroup (⊤ : Subgroup (V ≃ₗ[K] V)) v) := by
  refine ⟨⟨⟨rootReflection v (Unitary.toUnits ξ), Subgroup.mem_top _, ξ, rfl⟩, 1, fun h ↦ ?_⟩⟩
  have h1 : rootReflection v (Unitary.toUnits ξ) = rootReflection v 1 := by
    simpa using congr_arg Subtype.val h
  exact hξ (Subtype.ext (congr_arg Units.val (rootReflection_injective hv h1)))

/-- Every finite subgroup $S_G(a)$ of unitary scalars over a field $K$ is cyclic. -/
theorem isCyclic_orbitScalarSubgroup_of_finite (G : Subgroup (V ≃ₗ[K] V)) (a : V)
    [Finite (orbitScalarSubgroup G a)] : IsCyclic (orbitScalarSubgroup G a) :=
  isCyclic_of_injective_ringHom
    ((Units.coeHom K).comp (Unitary.toUnits.comp (orbitScalarSubgroup G a).subtype))
    fun _ _ hxy ↦ Subtype.ext (Subtype.ext hxy)

/-- When $a \neq 0$ and $R_{a, G}$ is finite, the orbit-scalar subgroup $S_G(a)$ is finite. -/
theorem finite_orbitScalarSubgroup (G : Subgroup (V ≃ₗ[K] V)) {a : V} (ha : a ≠ 0)
    [Finite (rootReflectionSubgroup G a)] : Finite (orbitScalarSubgroup G a) :=
  Finite.of_equiv _ (orbitScalarMulEquiv G ha).symm.toEquiv

/-- When $a \neq 0$ and $R_{a, G}$ is finite, the orbit-scalar subgroup $S_G(a)$ is cyclic. -/
theorem isCyclic_orbitScalarSubgroup (G : Subgroup (V ≃ₗ[K] V)) {a : V} (ha : a ≠ 0)
    [Finite (rootReflectionSubgroup G a)] : IsCyclic (orbitScalarSubgroup G a) := by
  have : Finite (orbitScalarSubgroup G a) := finite_orbitScalarSubgroup G ha
  exact isCyclic_orbitScalarSubgroup_of_finite G a

/-- When $a \neq 0$ and $R_{a, G}$ is finite, the root-reflection subgroup $R_{a, G}$ is cyclic. -/
theorem isCyclic_rootReflectionSubgroup (G : Subgroup (V ≃ₗ[K] V)) {a : V} (ha : a ≠ 0)
    [Finite (rootReflectionSubgroup G a)] : IsCyclic (rootReflectionSubgroup G a) := by
  have : IsCyclic (orbitScalarSubgroup G a) := isCyclic_orbitScalarSubgroup G ha
  exact isCyclic_of_surjective (orbitScalarMulEquiv G ha) (orbitScalarMulEquiv G ha).surjective
end OrbitScalarSubgroup
section RootAbelianizationAndCommutator
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
/-- Root abelianization homomorphism $\varpi_{G, a} : R_{a, G} \to G^{\mathrm{ab}}$. -/
noncomputable def rootReflectionToAbelianization (G : Subgroup (V ≃ₗ[K] V)) (a : V) :
    rootReflectionSubgroup G a →* Group.Abelianization G :=
  Group.Abelianization.of.comp (Subgroup.inclusion (rootReflectionSubgroup_le G a))

theorem rootReflectionToAbelianization_def (G : Subgroup (V ≃ₗ[K] V)) (a : V) :
    rootReflectionToAbelianization G a =
      Group.Abelianization.of.comp (Subgroup.inclusion (rootReflectionSubgroup_le G a)) := rfl

theorem rootReflectionToAbelianization_apply (G : Subgroup (V ≃ₗ[K] V)) (a : V)
    (s : rootReflectionSubgroup G a) : rootReflectionToAbelianization G a s =
      Group.Abelianization.of ⟨s.1, rootReflectionSubgroup_le G a s.2⟩ := rfl

@[simp, grind =] theorem detAbelianizationHom_rootReflectionToAbelianization
    (G : Subgroup (V ≃ₗ[K] V)) (a : V) (s : rootReflectionSubgroup G a) :
    G.detAbelianizationHom (rootReflectionToAbelianization G a s) =
      LinearEquiv.det (s : V ≃ₗ[K] V) :=
  G.detAbelianizationHom_of ⟨s.1, rootReflectionSubgroup_le G a s.2⟩

/-- On finite-dimensional Hermitian $V$ with $a \neq 0$, $\varpi_{G, a}$ is injective. -/
theorem rootReflectionToAbelianization_injective [FiniteDimensional K V]
    (G : Subgroup (V ≃ₗ[K] V)) {a : V} (ha : a ≠ 0) :
    Function.Injective (rootReflectionToAbelianization G a) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; rintro ⟨r, _, ξ, hξ_eq⟩ hs
  have hdet := congr_arg G.detAbelianizationHom (MonoidHom.mem_ker.mp hs)
  rw [detAbelianizationHom_rootReflectionToAbelianization, map_one] at hdet
  dsimp only at hdet; rw [hξ_eq, det_rootReflection ha] at hdet
  rw [hdet, rootReflection_one] at hξ_eq; exact Subtype.ext hξ_eq

/-- On finite-dimensional Hermitian $V$ ($a \neq 0$), $\varpi_{G, a}$ preserves element orders. -/
@[simp] theorem orderOf_rootReflectionToAbelianization [FiniteDimensional K V]
    (G : Subgroup (V ≃ₗ[K] V)) {a : V} (ha : a ≠ 0) (s : rootReflectionSubgroup G a) :
    orderOf (rootReflectionToAbelianization G a s) = orderOf s :=
  orderOf_injective (rootReflectionToAbelianization G a)
    (rootReflectionToAbelianization_injective G ha) s

/-- In any unitary subgroup $G \le \mathrm{U}(V)$ on finite-dimensional Hermitian $V$, the
abelianization projection preserves the order of every reflection $r \in \mathcal{R}(G)$. -/
theorem orderOf_abelianization_of_mem_reflections [FiniteDimensional K V]
    {G : Subgroup (V ≃ₗ[K] V)} (hG : ∀ g ∈ G, g.IsUnitary)
    {r : V ≃ₗ[K] V} (hr : r ∈ G.reflections) :
    orderOf (Group.Abelianization.of (⟨r, hr.1⟩ : G)) = orderOf r := by
  have hdvd₁ : orderOf (Group.Abelianization.of (⟨r, hr.1⟩ : G)) ∣ orderOf r :=
    Subgroup.orderOf_mk r hr.1 ▸ orderOf_map_dvd Group.Abelianization.of (⟨r, hr.1⟩ : G)
  have hdvd₂ : orderOf r ∣ orderOf (Group.Abelianization.of (⟨r, hr.1⟩ : G)) := by
    rw [← orderOf_det_of_isUnitary_of_isReflection (hG r hr.1) hr.2,
      ← G.detAbelianizationHom_of ⟨r, hr.1⟩]
    exact orderOf_map_dvd G.detAbelianizationHom (Group.Abelianization.of ⟨r, hr.1⟩)
  exact Nat.dvd_antisymm hdvd₁ hdvd₂
end RootAbelianizationAndCommutator
end ComplexReflectionGroup

namespace Subgroup
section CommutatorReflectionFree
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [ComplexReflectionGroup.IsHermitianInner K V]
/-- The embedded commutator subgroup $G' = [G, G]$ of any unitary subgroup $G \le \mathrm{U}(V)$ on
finite-dimensional Hermitian $V$ contains no reflections: $\mathcal{R}(G') = \emptyset$. -/
theorem reflections_commutatorSubgroup_eq_empty [FiniteDimensional K V]
    {G : Subgroup (V ≃ₗ[K] V)} (hG : ∀ g ∈ G, g.IsUnitary) :
    G.commutatorSubgroup.reflections = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
  rw [mem_reflections_iff, mem_commutatorSubgroup_iff] at hr
  rcases hr with ⟨⟨g, hg, rfl⟩, hrefl⟩
  apply ComplexReflectionGroup.det_ne_one_of_isUnitary_of_isReflection (hG g.1 g.2) hrefl
  rw [← G.detAbelianizationHom_of g, Group.Abelianization.of_eq_one_iff.mpr hg, map_one]

/-- The reflection subgroup $(G')_{\mathrm{refl}}$ of the commutator subgroup of any unitary
subgroup $G \le \mathrm{U}(V)$ on finite-dimensional Hermitian $V$ is trivial. -/
theorem reflectionSubgroup_commutatorSubgroup_eq_bot [FiniteDimensional K V]
    {G : Subgroup (V ≃ₗ[K] V)} (hG : ∀ g ∈ G, g.IsUnitary) :
    G.commutatorSubgroup.reflectionSubgroup = ⊥ := by
  rw [reflectionSubgroup_def, G.reflections_commutatorSubgroup_eq_empty hG, closure_empty]
end CommutatorReflectionFree
end Subgroup

namespace ComplexReflectionGroup
section SubgroupOfOrbits
variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
/-- $G$-orbit normal closure $\mathcal{N}_G(R) = \bigsqcup_{j \in \iota} \bigsqcup_{g \in G} g R_j
g^{-1}$ of an indexed family $R : \iota \to \mathrm{Subgroup}(\mathrm{GL}_K(V))$. -/
def subgroupOfOrbits (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*}
    (R : ι → Subgroup (V ≃ₗ[K] V)) : Subgroup (V ≃ₗ[K] V) :=
  ⨆ (j : ι) (g : G), (R j).map (MulAut.conj (g : V ≃ₗ[K] V)).toMonoidHom

theorem subgroupOfOrbits_def (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*}
    (R : ι → Subgroup (V ≃ₗ[K] V)) : subgroupOfOrbits G R =
      ⨆ (j : ι) (g : G), (R j).map (MulAut.conj (g : V ≃ₗ[K] V)).toMonoidHom := rfl

/-- Every $G$-conjugate $g R_j g^{-1}$ ($g \in G$) lies in `subgroupOfOrbits G R`. -/
theorem conj_le_subgroupOfOrbits (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*}
    (R : ι → Subgroup (V ≃ₗ[K] V)) (j : ι) {g : V ≃ₗ[K] V} (hg : g ∈ G) :
    (R j).map (MulAut.conj g).toMonoidHom ≤ subgroupOfOrbits G R :=
  le_iSup₂ (f := fun (j : ι) (g : G) ↦ (R j).map (MulAut.conj (g : V ≃ₗ[K] V)).toMonoidHom)
    j ⟨g, hg⟩

/-- Each representative subgroup $R_j$ lies in `subgroupOfOrbits G R`. -/
theorem le_subgroupOfOrbits (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*}
    (R : ι → Subgroup (V ≃ₗ[K] V)) (j : ι) : R j ≤ subgroupOfOrbits G R :=
  fun x hx ↦ conj_le_subgroupOfOrbits G R j G.one_mem ⟨x, hx, by simp⟩

@[simp, grind =] theorem subgroupOfOrbits_le_iff {G H : Subgroup (V ≃ₗ[K] V)} {ι : Type*}
    {R : ι → Subgroup (V ≃ₗ[K] V)} : subgroupOfOrbits G R ≤ H ↔
      ∀ (j : ι), ∀ g ∈ G, (R j).map (MulAut.conj g).toMonoidHom ≤ H := by
  rw [subgroupOfOrbits_def, iSup₂_le_iff]; exact forall_congr' fun _ ↦ Subtype.forall
end SubgroupOfOrbits
section IndependentOrbitAbelianization
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
/-- Orbit-product homomorphism $\Pi_{G, a} : \prod_j R_{a_j, G} \to G^{\mathrm{ab}}$,
$(s_j) \mapsto \prod_j \varpi_{G, a_j}(s_j)$. -/
noncomputable def orbitProductToAbelianization (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι]
    (a : ι → V) : (∀ j : ι, rootReflectionSubgroup G (a j)) →* Group.Abelianization G where
  toFun s := ∏ j : ι, rootReflectionToAbelianization G (a j) (s j)
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]

theorem orbitProductToAbelianization_apply (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι]
    (a : ι → V) (s : ∀ j : ι, rootReflectionSubgroup G (a j)) :
    orbitProductToAbelianization G a s = ∏ j : ι, rootReflectionToAbelianization G (a j) (s j) :=
  rfl

@[simp, grind =] theorem orbitProductToAbelianization_mulSingle (G : Subgroup (V ≃ₗ[K] V))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → V) (j : ι)
    (s : rootReflectionSubgroup G (a j)) :
    orbitProductToAbelianization G a (Pi.mulSingle j s) =
      rootReflectionToAbelianization G (a j) s := by
  rw [orbitProductToAbelianization_apply, Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.mulSingle_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- On finite-dimensional Hermitian $V$, $\Pi_{G, a}$ preserves orders on `Pi.mulSingle` ($a_j \neq
0$). -/
theorem orderOf_orbitProductToAbelianization_mulSingle [FiniteDimensional K V]
    (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → V)
    {j : ι} (ha : a j ≠ 0) (s : rootReflectionSubgroup G (a j)) :
    orderOf (orbitProductToAbelianization G a (Pi.mulSingle j s)) = orderOf s := by
  rw [orbitProductToAbelianization_mulSingle, orderOf_rootReflectionToAbelianization G ha]

/-- When $G \le \mathcal{N}_G((R_{a_j, G})_{j \in \iota})$, $\Pi_{G, a}$ is surjective. -/
theorem surjective_orbitProductToAbelianization (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*}
    [Fintype ι] (a : ι → V)
    (hgen : G ≤ subgroupOfOrbits G fun j ↦ rootReflectionSubgroup G (a j)) :
    Function.Surjective (orbitProductToAbelianization G a) := by
  classical
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  have hle : G ≤
      ((orbitProductToAbelianization G a).range.comap Group.Abelianization.of).map G.subtype := by
    refine hgen.trans (subgroupOfOrbits_le_iff.mpr fun j g hgG ↦ ?_)
    rintro _ ⟨r, hr, rfl⟩; have hrG : r ∈ G := rootReflectionSubgroup_le G (a j) hr
    have hconjG : g * r * g⁻¹ ∈ G := G.mul_mem (G.mul_mem hgG hrG) (G.inv_mem hgG)
    refine ⟨⟨g * r * g⁻¹, hconjG⟩, ⟨Pi.mulSingle j ⟨r, hr⟩, ?_⟩, rfl⟩
    rw [orbitProductToAbelianization_mulSingle, rootReflectionToAbelianization_apply,
      show (⟨g * r * g⁻¹, hconjG⟩ : G) = (⟨g, hgG⟩⁻¹)⁻¹ * ⟨r, hrG⟩ * ⟨g, hgG⟩⁻¹ by ext; simp,
      Group.Abelianization.of_inv_mul_mul]
  rintro x -; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rcases hle g.2 with ⟨g', hg', hval⟩; exact Subtype.ext hval ▸ hg'

/-- $(G, a)$ has *independent orbit abelianization* if $\Pi_{G, a}$ is bijective. -/
def HasIndependentOrbitAbelianization (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι]
    (a : ι → V) : Prop := Function.Bijective (orbitProductToAbelianization G a)

@[grind =] theorem hasIndependentOrbitAbelianization_iff (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*}
    [Fintype ι] (a : ι → V) : HasIndependentOrbitAbelianization G a ↔
      Function.Bijective (orbitProductToAbelianization G a) := Iff.rfl

/-- Canonical isomorphism $\Phi_{G, a}^{\mathrm{ab}} : \prod_j R_{a_j, G} \simeq^* G^{\mathrm{ab}}$
induced under `HasIndependentOrbitAbelianization G a`. -/
noncomputable def orbitProductMulEquivAbelianization (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*}
    [Fintype ι] (a : ι → V) (h : HasIndependentOrbitAbelianization G a) :
    (∀ j : ι, rootReflectionSubgroup G (a j)) ≃* Group.Abelianization G :=
  MulEquiv.ofBijective (orbitProductToAbelianization G a) h

theorem orbitProductMulEquivAbelianization_def (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι]
    (a : ι → V) (h : HasIndependentOrbitAbelianization G a) :
    orbitProductMulEquivAbelianization G a h =
      MulEquiv.ofBijective (orbitProductToAbelianization G a) h := rfl

@[simp, grind =] theorem orbitProductMulEquivAbelianization_apply (G : Subgroup (V ≃ₗ[K] V))
    {ι : Type*} [Fintype ι] (a : ι → V) (h : HasIndependentOrbitAbelianization G a)
    (s : ∀ j : ι, rootReflectionSubgroup G (a j)) :
    orbitProductMulEquivAbelianization G a h s = orbitProductToAbelianization G a s := rfl

/-- On `Pi.mulSingle j s`, `orbitProductMulEquivAbelianization` gives $\varpi_{G, a_j}(s)$. -/
theorem orbitProductMulEquivAbelianization_mulSingle (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → V) (h : HasIndependentOrbitAbelianization G a)
    (j : ι) (s : rootReflectionSubgroup G (a j)) :
    orbitProductMulEquivAbelianization G a h (Pi.mulSingle j s) =
      rootReflectionToAbelianization G (a j) s :=
  orbitProductToAbelianization_mulSingle G a j s

@[simp] theorem orbitProductMulEquivAbelianization_symm_rootReflectionToAbelianization
    (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → V)
    (h : HasIndependentOrbitAbelianization G a) (j : ι) (s : rootReflectionSubgroup G (a j)) :
    (orbitProductMulEquivAbelianization G a h).symm (rootReflectionToAbelianization G (a j) s) =
      Pi.mulSingle j s :=
  (orbitProductMulEquivAbelianization G a h).injective <| by
    rw [MulEquiv.apply_symm_apply, orbitProductMulEquivAbelianization_mulSingle]

@[simp] theorem orbitProductMulEquivAbelianization_symm_apply_of
    (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → V)
    (h : HasIndependentOrbitAbelianization G a) (j : ι) (s : rootReflectionSubgroup G (a j)) :
    (orbitProductMulEquivAbelianization G a h).symm
        (Group.Abelianization.of ⟨s.1, rootReflectionSubgroup_le G (a j) s.2⟩) =
      Pi.mulSingle j s :=
  orbitProductMulEquivAbelianization_symm_rootReflectionToAbelianization G a h j s

/-- Under `HasIndependentOrbitAbelianization G a`, $|G^{\mathrm{ab}}| = \prod_j |R_{a_j, G}|$. -/
theorem natCard_abelianization_eq_prod (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι]
    (a : ι → V) (h : HasIndependentOrbitAbelianization G a) :
    Nat.card (Group.Abelianization G) = ∏ j : ι, Nat.card (rootReflectionSubgroup G (a j)) := by
  rw [← Nat.card_congr (orbitProductMulEquivAbelianization G a h).toEquiv, Nat.card_pi]

/-- When $(G, a)$ has independent orbit abelianization along nonzero roots $a_j \neq 0$ with finite
$R_{a_j, G}$, $G^{\mathrm{ab}}$ is cyclic iff $\prod_j |R_{a_j, G}| = \mathrm{lcm}_j |R_{a_j, G}|$.
-/
theorem isCyclic_abelianization_of_hasIndependentOrbitAbelianization_iff
    (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι] (a : ι → V) (ha : ∀ j, a j ≠ 0)
    [∀ j, Finite (rootReflectionSubgroup G (a j))]
    (hind : HasIndependentOrbitAbelianization G a) :
    IsCyclic (Group.Abelianization G) ↔
      ∏ j : ι, Nat.card (rootReflectionSubgroup G (a j)) =
        Finset.univ.lcm fun j ↦ Nat.card (rootReflectionSubgroup G (a j)) := by
  have : ∀ j, IsCyclic (rootReflectionSubgroup G (a j)) :=
    fun j ↦ isCyclic_rootReflectionSubgroup G (ha j)
  rw [← (orbitProductMulEquivAbelianization G a hind).isCyclic, Group.isCyclic_pi_iff]
end IndependentOrbitAbelianization
section OrbitSeparationCriteria
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
/-- If $G \le \mathcal{N}_G((R_{a_j, G}))$ and homomorphisms $\chi_j : G \to R_{a_j, G}$ restrict
to $\mathrm{id}$ on $R_{a_j, G}$ and $1$ on $R_{a_i, G}$ ($i \neq j$), then $(G, a)$ has
independent orbit abelianization. -/
theorem hasIndependentOrbitAbelianization_of_orbit_hom
    (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι] (a : ι → V)
    (hgen : G ≤ subgroupOfOrbits G fun j ↦ rootReflectionSubgroup G (a j))
    (χ : ∀ j : ι, G →* rootReflectionSubgroup G (a j))
    (hχ_self : ∀ (j : ι) (s : rootReflectionSubgroup G (a j)),
      χ j ⟨s.1, rootReflectionSubgroup_le G (a j) s.2⟩ = s)
    (hχ_other : ∀ {i j : ι}, i ≠ j → ∀ s : rootReflectionSubgroup G (a i),
      χ j ⟨s.1, rootReflectionSubgroup_le G (a i) s.2⟩ = 1) :
    HasIndependentOrbitAbelianization G a := by
  refine ⟨fun s t hst ↦ funext fun j ↦ ?_, surjective_orbitProductToAbelianization G a hgen⟩
  have hj : ∀ u : ∀ i : ι, rootReflectionSubgroup G (a i),
      Group.Abelianization.lift (χ j) (orbitProductToAbelianization G a u) = u j := fun u ↦ by
    rw [orbitProductToAbelianization_apply, map_prod, Finset.prod_eq_single j]
    · rw [rootReflectionToAbelianization_apply]; simpa using hχ_self j (u j)
    · intro i _ hij; rw [rootReflectionToAbelianization_apply]; simpa using hχ_other hij (u i)
    · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
  rw [← hj s, ← hj t, hst]

/-- When $|\iota| \le 1$, $\dim_K V < \infty$, $a_j \neq 0$, and $G \le \mathcal{N}_G((R_{a_j,
G}))$, $(G, a)$ has independent orbit abelianization. -/
theorem hasIndependentOrbitAbelianization_of_subsingleton [FiniteDimensional K V]
    (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι] [Subsingleton ι] (a : ι → V)
    (ha : ∀ j, a j ≠ 0)
    (hgen : G ≤ subgroupOfOrbits G fun j ↦ rootReflectionSubgroup G (a j)) :
    HasIndependentOrbitAbelianization G a := by
  refine ⟨fun s t hst ↦ funext fun j ↦ ?_, surjective_orbitProductToAbelianization G a hgen⟩
  have heval : ∀ u : ∀ i : ι, rootReflectionSubgroup G (a i),
      orbitProductToAbelianization G a u = rootReflectionToAbelianization G (a j) (u j) := fun u ↦
    Finset.prod_eq_single j (fun i _ hij ↦ absurd (Subsingleton.elim i j) hij) fun hj ↦
      absurd (Finset.mem_univ j) hj
  rw [heval s, heval t] at hst; exact rootReflectionToAbelianization_injective G (ha j) hst

/-- For unique $\iota$ and $v \neq 0$, $(R_{v, G}, \mathrm{const}_v)$ has independent orbit
abelianization. -/
theorem hasIndependentOrbitAbelianization_rootReflectionSubgroup [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] [Unique ι] (G : Subgroup (V ≃ₗ[K] V)) {v : V} (hv : v ≠ 0) :
    HasIndependentOrbitAbelianization (rootReflectionSubgroup G v) (fun _ : ι ↦ v) :=
  hasIndependentOrbitAbelianization_of_subsingleton
    (rootReflectionSubgroup G v) (fun _ : ι ↦ v) (fun _ ↦ hv) fun _ hg ↦
      le_subgroupOfOrbits (rootReflectionSubgroup G v)
        (fun _ : ι ↦ rootReflectionSubgroup (rootReflectionSubgroup G v) v) default ⟨hg, hg.2⟩

/-- Any constant root family $j \mapsto v$ over a nontrivial finite index type $\iota$ fails
`HasIndependentOrbitAbelianization` whenever $R_{v, G} \neq \bot$. -/
theorem not_hasIndependentOrbitAbelianization_const
    (G : Subgroup (V ≃ₗ[K] V)) (ι : Type*) [Fintype ι] [Nontrivial ι] {v : V}
    (hv : rootReflectionSubgroup G v ≠ ⊥) :
    ¬ HasIndependentOrbitAbelianization G (fun _ : ι ↦ v) := by
  classical
  rintro ⟨hinj, -⟩; obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨s, hs1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hv
  let u : ι → rootReflectionSubgroup G v := Pi.mulSingle i s * Pi.mulSingle j s⁻¹
  have hu : orbitProductToAbelianization G (fun _ : ι ↦ v) u = 1 := by
    rw [map_mul, orbitProductToAbelianization_mulSingle, orbitProductToAbelianization_mulSingle,
      map_inv, mul_inv_cancel]
  have hu1 : u = 1 := hinj (hu.trans (map_one _).symm)
  have hsi : u i = s := by simp [u, Pi.mulSingle_eq_of_ne hij]
  exact hs1 (hsi.symm.trans (congr_fun hu1 i))
end OrbitSeparationCriteria
section CovariantFixAndScalarChar
/-- Pointwise stabilizer subgroup $K_\Phi = \{k \in \mathrm{GL}_K(V) \mid \Phi \circ k = \Phi\}$
of an arbitrary map $\Phi : V \to W$. -/
def covariantFixSubgroup {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (Φ : V → W) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g : V ≃ₗ[K] V | ∀ v, Φ (g v) = Φ v}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh v := by rw [mul_apply_eq_comp, hg (h v), hh v]
  inv_mem' {g} hg v := by
    have hcancel : g (g⁻¹ v) = v := by change (g * g⁻¹) v = v; rw [mul_inv_cancel]; rfl
    have h := hg (g⁻¹ v); rwa [hcancel, eq_comm] at h

theorem covariantFixSubgroup_def {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (Φ : V → W) : ((covariantFixSubgroup Φ : Subgroup (V ≃ₗ[K] V)) : Set (V ≃ₗ[K] V)) =
      {g : V ≃ₗ[K] V | ∀ v, Φ (g v) = Φ v} := rfl

@[simp, grind =] theorem mem_covariantFixSubgroup_iff {K V W : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V] {Φ : V → W} {g : V ≃ₗ[K] V} :
    g ∈ covariantFixSubgroup Φ ↔ ∀ v, Φ (g v) = Φ v := Iff.rfl

/-- If $g \in \mathrm{GL}_K(V)$ intertwines $\Phi : V \to W$ with $\rho : W \to W$ via
$\Phi(g(v)) = \rho(\Phi(v))$, then conjugation by $g$ preserves `covariantFixSubgroup Φ`. -/
theorem conj_mem_covariantFixSubgroup {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {Φ : V → W} {ρ : W → W} {g k : V ≃ₗ[K] V}
    (hg : ∀ v, Φ (g v) = ρ (Φ v)) (hk : k ∈ covariantFixSubgroup Φ) :
    g * k * g⁻¹ ∈ covariantFixSubgroup Φ := by
  rw [mem_covariantFixSubgroup_iff] at hk ⊢; intro v
  have hcancel : g (g⁻¹ v) = v := by change (g * g⁻¹) v = v; rw [mul_inv_cancel]; rfl
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hg (k (g⁻¹ v)), hk (g⁻¹ v), ← hg (g⁻¹ v), hcancel]

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
/-- If $G = \langle S \rangle \le \mathrm{GL}_K(V)$ and $\chi : G \to K^\times$ satisfies
$r_{b, \chi(x)} \in R_{b, G}$ for all $x \in S$, then $r_{b, \chi(g)} \in R_{b, G}$ on $G$. -/
theorem rootReflection_scalarChar_mem_of_eq_closure
    {G : Subgroup (V ≃ₗ[K] V)} {S : Set (V ≃ₗ[K] V)} (hG : G = Subgroup.closure S)
    (b : V) (χ : G →* Kˣ)
    (hS : ∀ x (hxS : x ∈ S),
      rootReflection b (χ ⟨x, hG ▸ Subgroup.subset_closure hxS⟩) ∈ rootReflectionSubgroup G b)
    (g : G) : rootReflection b (χ g) ∈ rootReflectionSubgroup G b := by
  let Q : Subgroup G := (rootReflectionSubgroup G b).comap ((rootReflectionHom b).comp χ)
  have hle : G ≤ Q.map G.subtype := by
    conv_lhs => rw [hG]
    exact (Subgroup.closure_le _).mpr fun x hxS ↦
      ⟨⟨x, hG ▸ Subgroup.subset_closure hxS⟩, hS x hxS, rfl⟩
  rcases hle g.2 with ⟨g', hg', hval⟩; exact Subtype.ext hval ▸ hg'

/-- Homomorphism $G \to R_{b, G}$, $g \mapsto r_{b, \chi(g)}$, for a scalar character $\chi$. -/
noncomputable def orbitHomOfScalarChar {G : Subgroup (V ≃ₗ[K] V)} (b : V) (χ : G →* Kˣ)
    (hχ : ∀ g : G, rootReflection b (χ g) ∈ rootReflectionSubgroup G b) :
    G →* rootReflectionSubgroup G b :=
  ((rootReflectionHom b).comp χ).codRestrict (rootReflectionSubgroup G b) hχ

theorem orbitHomOfScalarChar_def {G : Subgroup (V ≃ₗ[K] V)} (b : V) (χ : G →* Kˣ)
    (hχ : ∀ g : G, rootReflection b (χ g) ∈ rootReflectionSubgroup G b) :
    orbitHomOfScalarChar b χ hχ =
      ((rootReflectionHom b).comp χ).codRestrict (rootReflectionSubgroup G b) hχ := rfl

@[simp, grind =] theorem coe_orbitHomOfScalarChar_apply {G : Subgroup (V ≃ₗ[K] V)} (b : V)
    (χ : G →* Kˣ) (hχ : ∀ g : G, rootReflection b (χ g) ∈ rootReflectionSubgroup G b) (g : G) :
    (orbitHomOfScalarChar b χ hχ g : V ≃ₗ[K] V) = rootReflection b (χ g) := rfl

/-- When $R_{b, G} = \langle r_{b, \xi} \rangle$ and $\chi(r_{b, \xi}) = \xi$,
`orbitHomOfScalarChar b χ` restricts to the identity on $R_{b, G}$. -/
theorem orbitHomOfScalarChar_self_of_zpowers {G : Subgroup (V ≃ₗ[K] V)} {b : V}
    {gen : V ≃ₗ[K] V} {ξ : Kˣ} (hgen_eq : rootReflection b ξ = gen)
    (hzpow : rootReflectionSubgroup G b = Subgroup.zpowers gen) (χ : G →* Kˣ)
    (hχ_mem : ∀ g : G, rootReflection b (χ g) ∈ rootReflectionSubgroup G b)
    (hχ_gen : ∀ hg : gen ∈ G, χ ⟨gen, hg⟩ = ξ) (s : rootReflectionSubgroup G b) :
    orbitHomOfScalarChar b χ hχ_mem ⟨s.1, rootReflectionSubgroup_le G b s.2⟩ = s := by
  have hgen_mem : gen ∈ rootReflectionSubgroup G b := hzpow ▸ Subgroup.mem_zpowers gen
  have hs : s.1 ∈ Subgroup.zpowers gen := by rw [← hzpow]; exact s.2
  rcases Subgroup.mem_zpowers_iff.mp hs with ⟨k, hsk⟩
  have hs_eq : s = ⟨gen, hgen_mem⟩ ^ k := Subtype.ext hsk.symm
  have hg_eq : (⟨s.1, rootReflectionSubgroup_le G b s.2⟩ : G) =
      ⟨gen, rootReflectionSubgroup_le G b hgen_mem⟩ ^ k := Subtype.ext hsk.symm
  rw [hg_eq, hs_eq, map_zpow]; congr 1; apply Subtype.ext
  rw [coe_orbitHomOfScalarChar_apply, hχ_gen (rootReflectionSubgroup_le G b hgen_mem), hgen_eq]

/-- When $R_{a, G} = \langle g \rangle$ and $\chi(g) = 1$, `orbitHomOfScalarChar b χ` is trivial
on $R_{a, G}$. -/
theorem orbitHomOfScalarChar_of_ne_of_zpowers {G : Subgroup (V ≃ₗ[K] V)} {a b : V}
    {gen : V ≃ₗ[K] V} (hzpow : rootReflectionSubgroup G a = Subgroup.zpowers gen) (χ : G →* Kˣ)
    (hχ_mem : ∀ g : G, rootReflection b (χ g) ∈ rootReflectionSubgroup G b)
    (hχ_gen : ∀ hg : gen ∈ G, χ ⟨gen, hg⟩ = 1) (s : rootReflectionSubgroup G a) :
    orbitHomOfScalarChar b χ hχ_mem ⟨s.1, rootReflectionSubgroup_le G a s.2⟩ = 1 := by
  have hgen_mem : gen ∈ rootReflectionSubgroup G a := hzpow ▸ Subgroup.mem_zpowers gen
  have hs : s.1 ∈ Subgroup.zpowers gen := by rw [← hzpow]; exact s.2
  rcases Subgroup.mem_zpowers_iff.mp hs with ⟨k, hsk⟩
  have hg_eq : (⟨s.1, rootReflectionSubgroup_le G a s.2⟩ : G) =
      ⟨gen, rootReflectionSubgroup_le G a hgen_mem⟩ ^ k := Subtype.ext hsk.symm
  rw [hg_eq, map_zpow]
  suffices h1 :
      orbitHomOfScalarChar b χ hχ_mem ⟨gen, rootReflectionSubgroup_le G a hgen_mem⟩ = 1 by
    rw [h1, one_zpow]
  apply Subtype.ext
  rw [coe_orbitHomOfScalarChar_apply, hχ_gen (rootReflectionSubgroup_le G a hgen_mem),
    rootReflection_one, OneMemClass.coe_one]

/-- Cyclic scalar-character criterion for independent orbit abelianization when
$R_{a_j, G} = \langle g_j \rangle$ ($g_j = r_{a_j, \xi_j}$) and $\chi_j : G \to K^\times$ separate
the orbit generators. -/
theorem hasIndependentOrbitAbelianization_of_zpowers_scalarChar
    (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → V) (gen : ι → V ≃ₗ[K] V) (ξ : ι → Kˣ)
    (hgen_eq : ∀ j, rootReflection (a j) (ξ j) = gen j)
    (hzpow : ∀ j, rootReflectionSubgroup G (a j) = Subgroup.zpowers (gen j))
    (horb : G ≤ subgroupOfOrbits G fun j ↦ rootReflectionSubgroup G (a j))
    (χ : ι → G →* Kˣ)
    (hχ_mem : ∀ j (g : G), rootReflection (a j) (χ j g) ∈ rootReflectionSubgroup G (a j))
    (hχ_gen : ∀ (i j : ι) (hi : gen i ∈ G), χ j ⟨gen i, hi⟩ = if i = j then ξ j else 1) :
    HasIndependentOrbitAbelianization G a :=
  hasIndependentOrbitAbelianization_of_orbit_hom G a horb
    (fun j ↦ orbitHomOfScalarChar (a j) (χ j) (hχ_mem j))
    (fun j s ↦ orbitHomOfScalarChar_self_of_zpowers (hgen_eq j) (hzpow j) (χ j) (hχ_mem j)
      (fun hg ↦ by rw [hχ_gen j j hg]; simp) s)
    (fun {i j} hij s ↦ orbitHomOfScalarChar_of_ne_of_zpowers (hzpow i) (χ j) (hχ_mem j)
      (fun hg ↦ by rw [hχ_gen i j hg]; simp [hij]) s)
end CovariantFixAndScalarChar
section DihedralOrbitWitnesses
open scoped commutatorElement
private lemma modReflection_complex_eq_rootReflection :
    modReflection ℂ = rootReflection (![0, 1] : Fin 2 → ℂ) (-1 : ℂˣ) := by
  refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_
  · simp [inner_fin_apply, Fin.sum_univ_two]
  · simp [inner_fin_apply, Fin.sum_univ_two]; ring

private lemma isUnitary_modReflection_complex : (modReflection ℂ).IsUnitary :=
  modReflection_complex_eq_rootReflection ▸ isUnitary_rootReflection_neg_one ![0, 1]

/-- Every element of `dihedralG212 ℂ` is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_dihedralG212 {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hg : g ∈ dihedralG212 ℂ) : g.IsUnitary := by
  rw [dihedralG212_def] at hg; refine isUnitary_of_mem_closure ?_ hg
  rintro _ (rfl | rfl); exacts [isUnitary_shiftReflection_complex, isUnitary_modReflection_complex]

/-- Positive witness for `covariantFixSubgroup`: $S$ fixes $v \mapsto v_0 v_1$ on $\mathbb{C}^2$. -/
theorem shiftReflection_mem_covariantFixSubgroup_mul :
    shiftReflection ℂ ∈ covariantFixSubgroup fun v : Fin 2 → ℂ ↦ v 0 * v 1 :=
  mem_covariantFixSubgroup_iff.mpr fun v ↦ mul_comm (v 1) (v 0)

/-- Negative witness for `covariantFixSubgroup`: $\Omega$ moves $v \mapsto v_0 v_1$ on
$\mathbb{C}^2$. -/
theorem modReflection_notMem_covariantFixSubgroup_mul :
    modReflection ℂ ∉ covariantFixSubgroup fun v : Fin 2 → ℂ ↦ v 0 * v 1 := fun h ↦ by
  have h1 := mem_covariantFixSubgroup_iff.mp h ![1, 1]; norm_num at h1

/-- Active witness: the embedded commutator subgroup of `dihedralG212 ℂ` is nontrivial. -/
theorem commutatorSubgroup_dihedralG212_ne_bot :
    (dihedralG212 ℂ).commutatorSubgroup ≠ ⊥ := fun hbot ↦ by
  have hmem : ⁅shiftReflection ℂ, modReflection ℂ⁆ ∈ (dihedralG212 ℂ).commutatorSubgroup := by
    rw [Subgroup.commutatorSubgroup_eq_commutator]
    exact Subgroup.commutator_mem_commutator (shiftReflection_mem_dihedralG212 ℂ)
      (modReflection_mem_dihedralG212 ℂ)
  rw [hbot, Subgroup.mem_bot] at hmem
  have hv := congr_fun (DFunLike.congr_fun hmem ![1, 0]) 0
  simp [commutatorElement_def] at hv; norm_num at hv

/-- Active witness: `(dihedralG212 ℂ).commutatorSubgroup` is proper and reflection-free. -/
theorem commutatorSubgroup_dihedralG212_ne_self_and_reflections_eq_empty :
    (dihedralG212 ℂ).commutatorSubgroup ≠ dihedralG212 ℂ ∧
      (dihedralG212 ℂ).commutatorSubgroup.reflections = ∅ := by
  have hrefl : (dihedralG212 ℂ).commutatorSubgroup.reflections = ∅ :=
    Subgroup.reflections_commutatorSubgroup_eq_empty fun _ hg ↦ isUnitary_of_mem_dihedralG212 hg
  refine ⟨fun hself ↦ ?_, hrefl⟩
  have hs : shiftReflection ℂ ∈ (dihedralG212 ℂ).commutatorSubgroup.reflections :=
    ⟨hself.symm ▸ shiftReflection_mem_dihedralG212 ℂ, isReflection_shiftReflection_complex⟩
  rw [hrefl] at hs; exact hs

private lemma det_sq_eq_one_of_mem_dihedralG212 {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hg : g ∈ dihedralG212 ℂ) : (LinearEquiv.det g) ^ 2 = 1 := by
  have hle : dihedralG212 ℂ ≤ ((powMonoidHom 2).comp LinearEquiv.det).ker :=
    dihedralG212_le_iff.mpr ⟨by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply,
        shiftReflection_complex_eq_rootReflection,
        det_rootReflection (ne_of_apply_ne (· 0) one_ne_zero)]; norm_num, by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply,
        modReflection_complex_eq_rootReflection,
        det_rootReflection (ne_of_apply_ne (· 1) one_ne_zero)]; norm_num⟩
  exact hle hg

private lemma rootReflectionSubgroup_dihedralG212_eq_zpowers {a : Fin 2 → ℂ} (ha : a ≠ 0)
    (hr : rootReflection a (-1 : ℂˣ) ∈ dihedralG212 ℂ) :
    rootReflectionSubgroup (dihedralG212 ℂ) a = Subgroup.zpowers (rootReflection a (-1 : ℂˣ)) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨hr, -1, congr_arg _ (Units.ext rfl)⟩)
  rintro _ ⟨hgG, ξ, rfl⟩
  have hsq : (Unitary.toUnits ξ) ^ 2 = 1 :=
    det_rootReflection ha (Unitary.toUnits ξ) ▸ det_sq_eq_one_of_mem_dihedralG212 hgG
  rcases sq_eq_one_iff.mp
      (Units.val_pow_eq_pow_val (Unitary.toUnits ξ) 2 ▸ congrArg Units.val hsq) with h1 | hneg
  · rw [Units.ext (v := 1) h1, rootReflection_one]; exact Subgroup.one_mem _
  · rw [Units.ext (v := -1) hneg]; exact Subgroup.mem_zpowers _

private lemma prodSign_intertwine_of_mem_dihedralG212 {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hg : g ∈ dihedralG212 ℂ) :
    (∀ v : Fin 2 → ℂ, g v 0 * g v 1 = (g ![1, 1] 0 * g ![1, 1] 1) * (v 0 * v 1)) ∧
      (g ![1, 1] 0 * g ![1, 1] 1) ^ 2 = 1 := by
  rw [dihedralG212_def] at hg; induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨fun v ↦ by simp [mul_comm], by simp⟩
    · exact ⟨fun v ↦ by simp, by simp⟩
  | one => exact ⟨fun v ↦ by simp, by simp⟩
  | mul x y _ _ ihx ihy =>
    refine ⟨fun v ↦ ?_, ?_⟩
    · change x (y v) 0 * x (y v) 1 = (x (y ![1, 1]) 0 * x (y ![1, 1]) 1) * (v 0 * v 1)
      rw [ihx.1 (y v), ihy.1 v, ihx.1 (y ![1, 1]), ihy.1 ![1, 1]]; ring
    · change (x (y ![1, 1]) 0 * x (y ![1, 1]) 1) ^ 2 = 1
      rw [ihx.1 (y ![1, 1]), ihy.1 ![1, 1]]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_pow, ihx.2, ihy.2]
  | inv x _ ih =>
    have hc : ∀ u, x (x⁻¹ u) = u := fun u ↦ by change (x * x⁻¹) u = u; rw [mul_inv_cancel]; rfl
    have h2 := ih.1 (x⁻¹ ![1, 1]); rw [hc ![1, 1]] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h2
    refine ⟨fun v ↦ ?_, ?_⟩
    · have h1 := ih.1 (x⁻¹ v); rw [hc v] at h1
      linear_combination (x⁻¹ v 0 * x⁻¹ v 1) * h2 - (x⁻¹ ![1, 1] 0 * x⁻¹ ![1, 1] 1) * h1
    · have hsq : ((x ![1, 1] 0 * x ![1, 1] 1) * (x⁻¹ ![1, 1] 0 * x⁻¹ ![1, 1] 1)) ^ 2 = 1 := by
        rw [← h2]; norm_num
      rwa [mul_pow, ih.2, one_mul] at hsq

private noncomputable def dihedralProdChar : dihedralG212 ℂ →* ℂˣ where
  toFun g := Units.mk0 (g.1 ![1, 1] 0 * g.1 ![1, 1] 1) fun h0 ↦ by
    have hsq := (prodSign_intertwine_of_mem_dihedralG212 g.2).2
    rw [h0, zero_pow two_ne_zero] at hsq; exact zero_ne_one hsq
  map_one' := by ext; simp
  map_mul' g h := Units.ext <| by
    change g.1 (h.1 ![1, 1]) 0 * g.1 (h.1 ![1, 1]) 1 =
      (g.1 ![1, 1] 0 * g.1 ![1, 1] 1) * (h.1 ![1, 1] 0 * h.1 ![1, 1] 1)
    exact (prodSign_intertwine_of_mem_dihedralG212 g.2).1 (h.1 ![1, 1])

/-- Representative roots `![![1, -1], ![0, 1]]` for the two orbits of `dihedralG212 ℂ`. -/
def dihedralOrbitRoot : Fin 2 → (Fin 2 → ℂ) := ![![1, -1], ![0, 1]]

@[simp] theorem dihedralOrbitRoot_zero : dihedralOrbitRoot 0 = ![1, -1] := rfl

@[simp] theorem dihedralOrbitRoot_one : dihedralOrbitRoot 1 = ![0, 1] := rfl

/-- Both representative orbit roots of `dihedralG212 ℂ` are nonzero. -/
theorem dihedralOrbitRoot_ne_zero (j : Fin 2) : dihedralOrbitRoot j ≠ 0 := by
  fin_cases j <;> [exact ne_of_apply_ne (· 0) one_ne_zero; exact ne_of_apply_ne (· 1) one_ne_zero]

private lemma natCard_rootReflectionSubgroup_dihedralOrbitRoot (j : Fin 2) :
    Nat.card (rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot j)) = 2 := by
  have hz : rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot j) =
      Subgroup.zpowers (rootReflection (dihedralOrbitRoot j) (-1 : ℂˣ)) := by
    refine rootReflectionSubgroup_dihedralG212_eq_zpowers (dihedralOrbitRoot_ne_zero j) ?_
    fin_cases j
    · exact shiftReflection_complex_eq_rootReflection ▸ shiftReflection_mem_dihedralG212 ℂ
    · exact modReflection_complex_eq_rootReflection ▸ modReflection_mem_dihedralG212 ℂ
  have h2 : (-1 : ℂˣ) ^ 2 = 1 := by ext; norm_num
  have hne : (-1 : ℂˣ) ≠ 1 := fun h ↦ by
    have hv : (-1 : ℂ) = 1 := congr_arg Units.val h; norm_num at hv
  rw [hz, Nat.card_zpowers, orderOf_rootReflection (dihedralOrbitRoot_ne_zero j),
    orderOf_eq_prime h2 hne]

/-- Positive multi-orbit witness: the non-abelian dihedral group $G(2, 1, 2)_{\mathbb{C}}$ on
$\mathbb{C}^2$ satisfies `HasIndependentOrbitAbelianization` along `dihedralOrbitRoot`. -/
theorem hasIndependentOrbitAbelianization_dihedralG212 :
    HasIndependentOrbitAbelianization (dihedralG212 ℂ) dihedralOrbitRoot := by
  let gen : Fin 2 → ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) := ![shiftReflection ℂ, modReflection ℂ]
  have hgen_eq : ∀ j : Fin 2, rootReflection (dihedralOrbitRoot j) (-1 : ℂˣ) = gen j := fun j ↦ by
    fin_cases j <;> [exact shiftReflection_complex_eq_rootReflection.symm;
      exact modReflection_complex_eq_rootReflection.symm]
  have hgen_mem : ∀ j : Fin 2, gen j ∈ dihedralG212 ℂ := fun j ↦ by
    fin_cases j <;> [exact shiftReflection_mem_dihedralG212 ℂ;
      exact modReflection_mem_dihedralG212 ℂ]
  have hzpow : ∀ j : Fin 2,
      rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot j) = Subgroup.zpowers (gen j) :=
    fun j ↦ hgen_eq j ▸ rootReflectionSubgroup_dihedralG212_eq_zpowers (dihedralOrbitRoot_ne_zero j)
      ((hgen_eq j).symm ▸ hgen_mem j)
  have horb : dihedralG212 ℂ ≤ subgroupOfOrbits (dihedralG212 ℂ)
      fun j ↦ rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot j) :=
    dihedralG212_le_iff.mpr ⟨le_subgroupOfOrbits _ _ 0 (hzpow 0 ▸ Subgroup.mem_zpowers _),
      le_subgroupOfOrbits _ _ 1 (hzpow 1 ▸ Subgroup.mem_zpowers _)⟩
  let χ : Fin 2 → (dihedralG212 ℂ →* ℂˣ) :=
    ![(dihedralG212 ℂ).detHom * dihedralProdChar, dihedralProdChar]
  have hχ_mem : ∀ (j : Fin 2) (g : dihedralG212 ℂ),
      rootReflection (dihedralOrbitRoot j) (χ j g) ∈
        rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot j) := fun j g ↦ by
    have hsq_prod : (dihedralProdChar g) ^ 2 = 1 := Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact (prodSign_intertwine_of_mem_dihedralG212 g.2).2
    have hsq : (χ j g) ^ 2 = 1 := by
      fin_cases j
      · dsimp [χ]; rw [mul_pow, det_sq_eq_one_of_mem_dihedralG212 g.2, hsq_prod, one_mul]
      · exact hsq_prod
    rw [hzpow j, ← hgen_eq j]
    rcases sq_eq_one_iff.mp (Units.val_pow_eq_pow_val (χ j g) 2 ▸ congrArg Units.val hsq) with
      h1 | hneg
    · rw [Units.ext (v := 1) h1, rootReflection_one]; exact Subgroup.one_mem _
    · rw [Units.ext (v := -1) hneg]; exact Subgroup.mem_zpowers _
  refine hasIndependentOrbitAbelianization_of_zpowers_scalarChar (dihedralG212 ℂ)
    dihedralOrbitRoot gen (fun _ ↦ -1) hgen_eq hzpow horb χ hχ_mem fun i j _ ↦ ?_
  have ha0 : (![1, -1] : Fin 2 → ℂ) ≠ 0 := ne_of_apply_ne (· 0) one_ne_zero
  have ha1 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := ne_of_apply_ne (· 1) one_ne_zero
  fin_cases i <;> fin_cases j <;> apply Units.ext
  · change (LinearEquiv.det (shiftReflection ℂ) : ℂ) *
      (shiftReflection ℂ ![1, 1] 0 * shiftReflection ℂ ![1, 1] 1) = (-1 : ℂˣ)
    simp [shiftReflection_complex_eq_rootReflection, det_rootReflection ha0, inner_fin_apply,
      Fin.sum_univ_two]
  · change shiftReflection ℂ ![1, 1] 0 * shiftReflection ℂ ![1, 1] 1 = 1; simp
  · change (LinearEquiv.det (modReflection ℂ) : ℂ) *
      (modReflection ℂ ![1, 1] 0 * modReflection ℂ ![1, 1] 1) = 1
    simp [modReflection_complex_eq_rootReflection, det_rootReflection ha1, inner_fin_apply,
      Fin.sum_univ_two]
  · change modReflection ℂ ![1, 1] 0 * modReflection ℂ ![1, 1] 1 = (-1 : ℂˣ); simp

/-- The abelianization of `dihedralG212 ℂ` has order $4$ and is non-cyclic ($C_2 \times C_2$). -/
theorem natCard_and_not_isCyclic_abelianization_dihedralG212 :
    Nat.card (Group.Abelianization (dihedralG212 ℂ)) = 4 ∧
      ¬ IsCyclic (Group.Abelianization (dihedralG212 ℂ)) := by
  have : ∀ j : Fin 2,
      Finite (rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot j)) :=
    fun j ↦ Nat.finite_of_card_ne_zero
      (by rw [natCard_rootReflectionSubgroup_dihedralOrbitRoot j]; decide)
  refine ⟨?_, ?_⟩
  · rw [natCard_abelianization_eq_prod (dihedralG212 ℂ) dihedralOrbitRoot
      hasIndependentOrbitAbelianization_dihedralG212, Fin.prod_univ_two,
      natCard_rootReflectionSubgroup_dihedralOrbitRoot 0,
      natCard_rootReflectionSubgroup_dihedralOrbitRoot 1]
    decide
  · rw [isCyclic_abelianization_of_hasIndependentOrbitAbelianization_iff (dihedralG212 ℂ)
      dihedralOrbitRoot dihedralOrbitRoot_ne_zero hasIndependentOrbitAbelianization_dihedralG212,
      funext natCard_rootReflectionSubgroup_dihedralOrbitRoot]
    decide

/-- Positive witness: $R_{(0, 1), G(2, 1, 2)}$ on $\mathbb{C}^2$ has cyclic abelianization. -/
theorem isCyclic_abelianization_rootReflectionSubgroup_dihedralG212 :
    IsCyclic
      (Group.Abelianization (rootReflectionSubgroup (dihedralG212 ℂ) (![0, 1] : Fin 2 → ℂ))) := by
  have hfin : Finite (rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot 1)) :=
    Nat.finite_of_card_ne_zero
      (by rw [natCard_rootReflectionSubgroup_dihedralOrbitRoot 1]; decide)
  have hcyc : IsCyclic (rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot 1)) :=
    isCyclic_rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot_ne_zero 1)
  change IsCyclic
    (Group.Abelianization (rootReflectionSubgroup (dihedralG212 ℂ) (dihedralOrbitRoot 1)))
  exact isCyclic_of_surjective Group.Abelianization.of QuotientGroup.mk_surjective

/-- Negative witness: repeating `![0, 1]` across `Fin 2` on `dihedralG212 ℂ` fails
`HasIndependentOrbitAbelianization`. -/
theorem not_hasIndependentOrbitAbelianization_dihedralG212_const :
    ¬ HasIndependentOrbitAbelianization (dihedralG212 ℂ)
      (fun _ : Fin 2 ↦ (![0, 1] : Fin 2 → ℂ)) := by
  refine not_hasIndependentOrbitAbelianization_const (dihedralG212 ℂ) (Fin 2) fun hbot ↦ ?_
  have hmem : modReflection ℂ ∈
      rootReflectionSubgroup (dihedralG212 ℂ) (![0, 1] : Fin 2 → ℂ) :=
    ⟨modReflection_mem_dihedralG212 ℂ, -1, by
      rw [show Unitary.toUnits (-1 : unitary ℂ) = (-1 : ℂˣ) from Units.ext rfl]
      exact modReflection_complex_eq_rootReflection⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  exact isReflection_modReflection_complex.ne_one hmem
end DihedralOrbitWitnesses
end ComplexReflectionGroup
end
