module

public import PaperLib.AlgebraicTopology.Equivariant.CyclicMackey.Subgroups
public import PaperLib.AlgebraicTopology.Equivariant.MackeyFunctor
public import Mathlib.Algebra.Exact.Basic

/-!
# Parametrized Integer and Quotient Mackey Functors on Cyclic Prime-Power Groups

Dual constant Mackey functors `MackeyFunctor.constDual` on finite commutative groups, parametrized
constant-value integer Mackey functors $\underline{\mathbb{Z}}(i, j)$, canonical inclusions
$\underline{\mathbb{Z}}(i + j, j) \hookrightarrow \underline{\mathbb{Z}}$, and quotient Mackey
functors $\underline{B}_{i, j}$ on cyclic prime-power groups `Multiplicative (ZMod (p ^ k))` for
prime `p` and arbitrary `i, j : ℕ`.

## Main declarations

- `AlgebraicTopology.MackeyFunctor.constDual`,
  `AlgebraicTopology.MackeyFunctor.isCohomological_constDual`: dual constant Mackey functor
  $\underline{A}^*$ on a finite commutative group.
- `AlgebraicTopology.cyclicIntResExp`, `AlgebraicTopology.cyclicIntTrExp`,
  `AlgebraicTopology.cyclicIntMackey`: parametrized integer Mackey functors
  $\underline{\mathbb{Z}}(i, j)$ for all `i, j : ℕ`, cohomologicality, step/multi-step formulas,
  and diagonal/dual identifications.
- `AlgebraicTopology.cyclicIntMackeyIncl`, `AlgebraicTopology.cyclicQuotExp`,
  `AlgebraicTopology.cyclicQuotMackey`, `AlgebraicTopology.cyclicQuotMackeyProj`,
  `AlgebraicTopology.cyclicQuotMackeyResEquiv`: canonical injection
  $\underline{\mathbb{Z}}(i + j, j) \hookrightarrow \underline{\mathbb{Z}}$, quotient Mackey
  functor $\underline{B}_{i, j}$, levelwise short exactness
  $0 \to \underline{\mathbb{Z}}(i + j, j) \to \underline{\mathbb{Z}} \to
  \underline{B}_{i, j} \to 0$, cohomologicality, cardinality, vanishing below `j`, restriction
  equivalences above `i + j`, and `[Nontrivial]` witnesses at `p = 3, k = 2`.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### 1. Dual Constant Mackey Functor `MackeyFunctor.constDual` -/

section CommGroupHelpers

private lemma map_conj_eq_self_comm {G : Type*} [CommGroup G] (g : G) (H : Subgroup G) :
    H.map (MulAut.conj g).toMonoidHom = H := by ext x; simp [MulAut.conj_apply]

private lemma eq_of_map_conj_eq_comm {G : Type*} [CommGroup G] {H K : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g).toMonoidHom = K) : H = K := (map_conj_eq_self_comm g H).symm.trans h

private lemma index_eq_card_doubleCoset_mul_relIndex {G : Type*} [CommGroup G] [Finite G]
    (H K L : Subgroup G) (hKL : K ≤ L) :
    H.relIndex L =
      Nat.card (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) *
        (K ⊓ H).relIndex K := by
  classical
  let _ : Fintype (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) :=
    Fintype.ofFinite _
  have hrel : (H.subgroupOf L).index = H.relIndex L := rfl
  have hinf : K.subgroupOf L ⊓ H.subgroupOf L = (K ⊓ H).subgroupOf L := rfl
  rw [← hrel, TauCeti.index_eq_sum_relIndex_mackeySubgroup (H.subgroupOf L) (K.subgroupOf L)]
  simp [hinf, Subgroup.relIndex_subgroupOf hKL, Nat.card_eq_fintype_card]

private def doubleCosetSwapComm {L : Type*} [Group L] (A B : Subgroup L) :
    DoubleCoset.Quotient (A : Set L) (B : Set L) ≃
      DoubleCoset.Quotient (B : Set L) (A : Set L) where
  toFun := Quotient.map' (fun x : L ↦ x⁻¹) fun x y hxy ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.rel_iff.mp hxy
    refine DoubleCoset.rel_iff.mpr ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
    rw [hab]; simp [mul_inv_rev, mul_assoc]
  invFun := Quotient.map' (fun x : L ↦ x⁻¹) fun x y hxy ↦ by
    obtain ⟨b, hb, a, ha, hba⟩ := DoubleCoset.rel_iff.mp hxy
    refine DoubleCoset.rel_iff.mpr ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
    rw [hba]; simp [mul_inv_rev, mul_assoc]
  left_inv q := Quotient.inductionOn' q fun x ↦ congrArg (DoubleCoset.mk A B) (inv_inv x)
  right_inv q := Quotient.inductionOn' q fun x ↦ congrArg (DoubleCoset.mk B A) (inv_inv x)

private lemma relIndex_eq_card_doubleCoset_mul_relIndex_comm {G : Type*} [CommGroup G] [Finite G]
    {H K L : Subgroup G} (hHL : H ≤ L) :
    K.relIndex L =
      Nat.card (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) *
        (H ⊓ K).relIndex H := by
  rw [Nat.card_congr (doubleCosetSwapComm (K.subgroupOf L) (H.subgroupOf L))]
  exact index_eq_card_doubleCoset_mul_relIndex K H L hHL

private lemma card_doubleCoset_of_le_left {G : Type*} [CommGroup G] [Finite G]
    {H K L : Subgroup G} (hHK : H ≤ K) (hKL : K ≤ L) :
    Nat.card (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) =
      K.relIndex L := by
  have hsum := index_eq_card_doubleCoset_mul_relIndex H K L hKL
  rw [inf_eq_right.mpr hHK] at hsum
  have hmul : H.relIndex L = K.relIndex L * H.relIndex K := by
    rw [mul_comm, Subgroup.relIndex_mul_relIndex H K L hHK hKL]
  exact Nat.eq_of_mul_eq_mul_right (by rw [Subgroup.relIndex]; exact Subgroup.index_pos)
    (hsum.symm.trans hmul)

private lemma card_doubleCoset_of_le_right {G : Type*} [CommGroup G] [Finite G]
    {H K L : Subgroup G} (hKH : K ≤ H) (hHL : H ≤ L) :
    Nat.card (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) =
      H.relIndex L := by
  rw [Nat.card_congr (doubleCosetSwapComm (K.subgroupOf L) (H.subgroupOf L))]
  exact card_doubleCoset_of_le_left hKH hHL

private lemma mackeyFunctor_int_eq {G : Type*} [Group G] [Finite G] (M N : MackeyFunctor ℤ G)
    (hobj : M.obj = fun _ ↦ ℤ) (hobj' : N.obj = fun _ ↦ ℤ)
    (hadd : ∀ H, HEq (M.addCommMonoid H) (inferInstance : AddCommMonoid ℤ))
    (hadd' : ∀ H, HEq (N.addCommMonoid H) (inferInstance : AddCommMonoid ℤ))
    (hmod : ∀ H, HEq (M.module H) (inferInstance : Module ℤ ℤ))
    (hmod' : ∀ H, HEq (N.module H) (inferInstance : Module ℤ ℤ))
    (hres : ∀ (K H : Subgroup G) (hle : K ≤ H), HEq (M.res hle) (N.res hle))
    (htr : ∀ (K H : Subgroup G) (hle : K ≤ H), HEq (M.tr hle) (N.tr hle))
    (hconj : ∀ (H K : Subgroup G) (g : G) (he : H.map (MulAut.conj g).toMonoidHom = K),
      HEq (M.conj g he) (N.conj g he)) : M = N := by
  cases M with | @mk obj₁ add₁ mod₁ res₁ tr₁ conj₁ _ _ _ _ _ _ _ _ _ _ =>
  cases N with | @mk obj₂ add₂ mod₂ res₂ tr₂ conj₂ _ _ _ _ _ _ _ _ _ _ =>
  dsimp only at hobj hobj' hadd hadd' hmod hmod' hres htr hconj
  subst hobj; subst hobj'
  have haddEq : add₁ = add₂ := funext fun H ↦ eq_of_heq ((hadd H).trans (hadd' H).symm)
  subst haddEq
  have hmodEq : mod₁ = mod₂ := funext fun H ↦ eq_of_heq ((hmod H).trans (hmod' H).symm)
  subst hmodEq
  have hresEq : @res₁ = @res₂ := funext fun K ↦ funext fun H ↦ funext fun hle ↦
    eq_of_heq (hres K H hle)
  have htrEq : @tr₁ = @tr₂ := funext fun K ↦ funext fun H ↦ funext fun hle ↦
    eq_of_heq (htr K H hle)
  have hconjEq : @conj₁ = @conj₂ := funext fun H ↦ funext fun K ↦ funext fun g ↦ funext fun he ↦
    eq_of_heq (hconj H K g he)
  subst hresEq; subst htrEq; subst hconjEq; rfl

private lemma int_linearMap_eq_of_apply {f g : ℤ →ₗ[ℤ] ℤ} (h : ∀ z : ℤ, f z = g z) : f = g :=
  LinearMap.ext h

private lemma zmod_intCast_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (Int.cast : ℤ → ZMod n) := fun x ↦ ⟨(x.val : ℤ), by simp⟩

private lemma zmod_pow_linearMap_ext {p a b : ℕ} [Fact p.Prime]
    {f g : ZMod (p ^ a) →ₗ[ℤ] ZMod (p ^ b)}
    (h : ∀ z : ℤ, f (z : ZMod (p ^ a)) = g (z : ZMod (p ^ a))) : f = g := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := zmod_intCast_surjective _ x; exact h z

end CommGroupHelpers

namespace MackeyFunctor

section ConstDual
variable (R : Type*) [Semiring R] (G : Type*) [CommGroup G] [Finite G]
  (A : Type*) [AddCommMonoid A] [Module R A]

/-- Dual constant Mackey functor `constDual R G A` ($\underline{A}^*$) for a finite commutative
group `G`, with constant value `A`, restriction `res_K^H = [H : K] • id_A`, transfer
`tr_K^H = id_A`, and identity conjugation. -/
noncomputable def constDual : MackeyFunctor R G where
  obj _ := A; res {K H} _ := K.relIndex H • LinearMap.id; tr _ := LinearMap.id
  conj _ _ := LinearMap.id; tr_refl _ := rfl; tr_comp _ _ := rfl; conj_one _ _ := rfl
  conj_mul _ _ _ _ _ := rfl; conj_mem _ _ := rfl; conj_tr _ _ _ _ _ := rfl
  res_refl _ := by simp
  res_comp {J K H} hJK hKH := by
    ext a; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← mul_smul, Subgroup.relIndex_mul_relIndex J K H hJK hKH]
  conj_res _ _ hK hH _ := by
    cases eq_of_map_conj_eq_comm hK; cases eq_of_map_conj_eq_comm hH; rfl
  mackey {H K L} hHL _ := by
    classical
    let _ : Fintype (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) :=
      Fintype.ofFinite _
    rw [LinearMap.comp_id, finsum_eq_sum_of_fintype]
    have hcard := relIndex_eq_card_doubleCoset_mul_relIndex_comm hHL (K := K)
    rw [Nat.card_eq_fintype_card] at hcard
    ext a
    simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hconst : ∀ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
        (H ⊓ K.map (MulAut.conj ((Quotient.out D : L) : G)⁻¹).toMonoidHom).relIndex H • a =
          (H ⊓ K).relIndex H • a := fun D ↦ by rw [map_conj_eq_self_comm]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← mul_smul, hcard]

/-- Underlying module of `constDual R G A` at a subgroup `H` is `A`. -/
theorem constDual_obj (H : Subgroup G) : (constDual R G A).obj H = A := rfl

/-- Restriction along `K ≤ H` on `constDual R G A` multiplies by `[H : K]`. -/
@[simp, grind =] theorem constDual_res_apply {K H : Subgroup G} (h : K ≤ H) (a : A) :
    (constDual R G A).res h a = K.relIndex H • a := rfl

/-- Transfer on `constDual R G A` is the identity on `A`. -/
@[simp, grind =] theorem constDual_tr_apply {K H : Subgroup G} (h : K ≤ H) (a : A) :
    (constDual R G A).tr h a = a := rfl

/-- Conjugation on `constDual R G A` is the identity on `A`. -/
@[simp, grind =] theorem constDual_conj_apply {H K : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (a : A) : (constDual R G A).conj g h a = a := rfl

/-- The dual constant Mackey functor `constDual R G A` is cohomological. -/
theorem isCohomological_constDual : (constDual R G A).IsCohomological :=
  fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl

end ConstDual
end MackeyFunctor

/-! ### 2. Parametrized Integer Mackey Functors $\underline{\mathbb{Z}}(i, j)$ -/

section CyclicIntMackey

/-- Exponent of `p` in the restriction map from level `n` to level `m` of
$\underline{\mathbb{Z}}(i, j)$, defined as the number of steps `s ∈ [m, n)` with `j ≤ s < i`. -/
def cyclicIntResExp (i j m n : ℕ) : ℕ :=
  ((Finset.Ico m n).filter fun s ↦ j ≤ s ∧ s < i).card

/-- Definitional formula for `cyclicIntResExp i j m n`. -/
theorem cyclicIntResExp_def (i j m n : ℕ) :
    cyclicIntResExp i j m n = ((Finset.Ico m n).filter fun s ↦ j ≤ s ∧ s < i).card := rfl

/-- Exponent of `p` in the transfer map from level `m` to level `n` of
$\underline{\mathbb{Z}}(i, j)$, defined as the number of steps `s ∈ [m, n)` outside `[j, i)`. -/
def cyclicIntTrExp (i j m n : ℕ) : ℕ :=
  ((Finset.Ico m n).filter fun s ↦ ¬ (j ≤ s ∧ s < i)).card

/-- Definitional formula for `cyclicIntTrExp i j m n`. -/
theorem cyclicIntTrExp_def (i j m n : ℕ) :
    cyclicIntTrExp i j m n = ((Finset.Ico m n).filter fun s ↦ ¬ (j ≤ s ∧ s < i)).card := rfl

/-- At equal levels, `cyclicIntResExp i j m m = 0`. -/
@[simp, grind =] theorem cyclicIntResExp_self (i j m : ℕ) : cyclicIntResExp i j m m = 0 := by
  simp [cyclicIntResExp_def]

/-- At equal levels, `cyclicIntTrExp i j m m = 0`. -/
@[simp, grind =] theorem cyclicIntTrExp_self (i j m : ℕ) : cyclicIntTrExp i j m m = 0 := by
  simp [cyclicIntTrExp_def]

/-- Sum identity `cyclicIntResExp i j m n + cyclicIntTrExp i j m n = n - m`. -/
theorem cyclicIntResExp_add_cyclicIntTrExp (i j m n : ℕ) :
    cyclicIntResExp i j m n + cyclicIntTrExp i j m n = n - m := by
  rw [cyclicIntResExp_def, cyclicIntTrExp_def, Finset.card_filter_add_card_filter_not, Nat.card_Ico]

/-- Additivity of `cyclicIntResExp` across ordered levels `m₁ ≤ m₂ ≤ m₃`. -/
theorem cyclicIntResExp_add {i j m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    cyclicIntResExp i j m₁ m₂ + cyclicIntResExp i j m₂ m₃ = cyclicIntResExp i j m₁ m₃ := by
  rw [cyclicIntResExp_def, cyclicIntResExp_def, cyclicIntResExp_def,
    ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive m₁ m₂ m₃)

/-- Additivity of `cyclicIntTrExp` across ordered levels `m₁ ≤ m₂ ≤ m₃`. -/
theorem cyclicIntTrExp_add {i j m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    cyclicIntTrExp i j m₁ m₂ + cyclicIntTrExp i j m₂ m₃ = cyclicIntTrExp i j m₁ m₃ := by
  rw [cyclicIntTrExp_def, cyclicIntTrExp_def, cyclicIntTrExp_def,
    ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive m₁ m₂ m₃)

/-- Single-step formula for `cyclicIntResExp i j m (m + 1)`. -/
@[simp, grind =] theorem cyclicIntResExp_succ (i j m : ℕ) :
    cyclicIntResExp i j m (m + 1) = if j ≤ m ∧ m < i then 1 else 0 := by
  rw [cyclicIntResExp_def, Nat.Ico_succ_singleton]
  split_ifs with h <;> simp [Finset.filter_singleton, h]

/-- Single-step formula for `cyclicIntTrExp i j m (m + 1)`. -/
@[simp, grind =] theorem cyclicIntTrExp_succ (i j m : ℕ) :
    cyclicIntTrExp i j m (m + 1) = if j ≤ m ∧ m < i then 0 else 1 := by
  have h := cyclicIntResExp_add_cyclicIntTrExp i j m (m + 1)
  rw [cyclicIntResExp_succ] at h; split_ifs at h ⊢ <;> omega

/-- Closed form of `cyclicIntResExp i j m n` as `min n i - max m j`. -/
theorem cyclicIntResExp_eq_sub (i j m n : ℕ) :
    cyclicIntResExp i j m n = min n i - max m j := by
  have hset : (Finset.Ico m n).filter (fun s ↦ j ≤ s ∧ s < i) = Finset.Ico (max m j) (min n i) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]; tauto
  rw [cyclicIntResExp_def, hset, Nat.card_Ico]

/-- On the diagonal `i = j`, `cyclicIntResExp i i m n = 0`. -/
@[simp, grind =] theorem cyclicIntResExp_diag (i m n : ℕ) : cyclicIntResExp i i m n = 0 := by
  rw [cyclicIntResExp_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _; omega

/-- On the diagonal `i = j`, `cyclicIntTrExp i i m n = n - m`. -/
@[simp, grind =] theorem cyclicIntTrExp_diag (i m n : ℕ) : cyclicIntTrExp i i m n = n - m := by
  have h := cyclicIntResExp_add_cyclicIntTrExp i i m n; rw [cyclicIntResExp_diag] at h; omega

/-- When `j = 0` and `n ≤ i`, `cyclicIntResExp i 0 m n = n - m`. -/
theorem cyclicIntResExp_zero_of_le {i m n : ℕ} (hni : n ≤ i) :
    cyclicIntResExp i 0 m n = n - m := by
  rw [cyclicIntResExp_def, Finset.filter_true_of_mem, Nat.card_Ico]
  intro s hs; rw [Finset.mem_Ico] at hs; exact ⟨Nat.zero_le s, lt_of_lt_of_le hs.2 hni⟩

/-- When `j = 0` and `n ≤ i`, `cyclicIntTrExp i 0 m n = 0`. -/
theorem cyclicIntTrExp_zero_of_le {i m n : ℕ} (hni : n ≤ i) :
    cyclicIntTrExp i 0 m n = 0 := by
  have h := cyclicIntResExp_add_cyclicIntTrExp i 0 m n
  rw [cyclicIntResExp_zero_of_le hni] at h; omega

/-- Parametrized constant-value integer Mackey functor $\underline{\mathbb{Z}}(i, j)$ on
`Multiplicative (ZMod (p ^ k))` for prime `p` and arbitrary `i, j : ℕ`: every subgroup value is `ℤ`,
restriction is multiplication by `p ^ cyclicIntResExp i j (level K) (level H)`, transfer is
multiplication by `p ^ cyclicIntTrExp i j (level K) (level H)`, and conjugation is the identity. -/
noncomputable def cyclicIntMackey (p k i j : ℕ) [Fact p.Prime] :
    MackeyFunctor ℤ (Multiplicative (ZMod (p ^ k))) where
  obj _ := ℤ
  res {K H} _ :=
    (p ^ cyclicIntResExp i j (cyclicPGroupSubgroupLevel K) (cyclicPGroupSubgroupLevel H)) •
      LinearMap.id
  tr {K H} _ :=
    (p ^ cyclicIntTrExp i j (cyclicPGroupSubgroupLevel K) (cyclicPGroupSubgroupLevel H)) •
      LinearMap.id
  conj _ _ := LinearMap.id; conj_one _ _ := rfl; conj_mul _ _ _ _ _ := rfl; conj_mem _ _ := rfl
  res_refl _ := by simp
  tr_refl _ := by simp
  res_comp {J K H} hJK hKH := by
    have h₁₂ := cyclicPGroupSubgroupLevel_le_iff.mpr hJK
    have h₂₃ := cyclicPGroupSubgroupLevel_le_iff.mpr hKH
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← mul_smul, ← pow_add, cyclicIntResExp_add h₁₂ h₂₃]
  tr_comp {J K H} hJK hKH := by
    have h₁₂ := cyclicPGroupSubgroupLevel_le_iff.mpr hJK
    have h₂₃ := cyclicPGroupSubgroupLevel_le_iff.mpr hKH
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← mul_smul, mul_comm, ← pow_add, cyclicIntTrExp_add h₁₂ h₂₃]
  conj_res _ _ hK hH _ := by
    cases eq_of_map_conj_eq_comm hK; cases eq_of_map_conj_eq_comm hH; rfl
  conj_tr _ _ hK hH _ := by
    cases eq_of_map_conj_eq_comm hK; cases eq_of_map_conj_eq_comm hH; rfl
  mackey {H K L} hHL hKL := by
    classical
    let _ : Fintype (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) :=
      Fintype.ofFinite _
    have hHL_lvl := cyclicPGroupSubgroupLevel_le_iff.mpr hHL
    have hKL_lvl := cyclicPGroupSubgroupLevel_le_iff.mpr hKL
    rw [finsum_eq_sum_of_fintype]
    rcases le_total_subgroup_cyclicPGroup H K with hHK | hKH
    · have hHK_lvl := cyclicPGroupSubgroupLevel_le_iff.mpr hHK
      have hcard := card_doubleCoset_of_le_left hHK hKL
      rw [Nat.card_eq_fintype_card, relIndex_eq_pow_level_sub hKL] at hcard
      refine LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.sum_apply]
      have hterm : ∀ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
          (p ^ cyclicIntTrExp i j
            (cyclicPGroupSubgroupLevel (K ⊓ H.map (MulAut.conj ((Quotient.out D : L) :
              Multiplicative (ZMod (p ^ k)))).toMonoidHom)) (cyclicPGroupSubgroupLevel K)) •
          ((p ^ cyclicIntResExp i j
            (cyclicPGroupSubgroupLevel (H ⊓ K.map (MulAut.conj ((Quotient.out D : L) :
              Multiplicative (ZMod (p ^ k)))⁻¹).toMonoidHom)) (cyclicPGroupSubgroupLevel H)) • z) =
            (p ^ cyclicIntTrExp i j (cyclicPGroupSubgroupLevel H)
              (cyclicPGroupSubgroupLevel K)) • z := fun D ↦ by
        rw [map_conj_eq_self_comm, map_conj_eq_self_comm, inf_eq_right.mpr hHK,
          inf_eq_left.mpr hHK, cyclicIntResExp_self, pow_zero, one_smul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcard, ← mul_smul, ← pow_add]
      congr 2
      have hsumK := cyclicIntResExp_add_cyclicIntTrExp i j
        (cyclicPGroupSubgroupLevel K) (cyclicPGroupSubgroupLevel L)
      have htr := cyclicIntTrExp_add hHK_lvl hKL_lvl (i := i) (j := j)
      omega
    · have hKH_lvl := cyclicPGroupSubgroupLevel_le_iff.mpr hKH
      have hcard := card_doubleCoset_of_le_right hKH hHL
      rw [Nat.card_eq_fintype_card, relIndex_eq_pow_level_sub hHL] at hcard
      refine LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.sum_apply]
      have hterm : ∀ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
          (p ^ cyclicIntTrExp i j
            (cyclicPGroupSubgroupLevel (K ⊓ H.map (MulAut.conj ((Quotient.out D : L) :
              Multiplicative (ZMod (p ^ k)))).toMonoidHom)) (cyclicPGroupSubgroupLevel K)) •
          ((p ^ cyclicIntResExp i j
            (cyclicPGroupSubgroupLevel (H ⊓ K.map (MulAut.conj ((Quotient.out D : L) :
              Multiplicative (ZMod (p ^ k)))⁻¹).toMonoidHom)) (cyclicPGroupSubgroupLevel H)) • z) =
            (p ^ cyclicIntResExp i j (cyclicPGroupSubgroupLevel K)
              (cyclicPGroupSubgroupLevel H)) • z := fun D ↦ by
        rw [map_conj_eq_self_comm, map_conj_eq_self_comm, inf_eq_left.mpr hKH,
          inf_eq_right.mpr hKH, cyclicIntTrExp_self, pow_zero, one_smul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcard, ← mul_smul, ← pow_add]
      congr 2
      have hsumH := cyclicIntResExp_add_cyclicIntTrExp i j
        (cyclicPGroupSubgroupLevel H) (cyclicPGroupSubgroupLevel L)
      have hres := cyclicIntResExp_add hKH_lvl hHL_lvl (i := i) (j := j)
      omega

section CyclicIntMackeyAPI
variable {p : ℕ} [Fact p.Prime]

/-- Underlying module of `cyclicIntMackey p k i j` at every subgroup `H` is `ℤ`. -/
theorem cyclicIntMackey_obj (k i j : ℕ) (H : Subgroup (Multiplicative (ZMod (p ^ k)))) :
    (cyclicIntMackey p k i j).obj H = ℤ := rfl

/-- Pointwise formula for restriction on `cyclicIntMackey p k i j`. -/
@[simp, grind =] theorem cyclicIntMackey_res_apply (k i j : ℕ)
    {K H : Subgroup (Multiplicative (ZMod (p ^ k)))} (h : K ≤ H) (z : ℤ) :
    ((cyclicIntMackey p k i j).res h z : ℤ) =
      ((p ^ cyclicIntResExp i j (cyclicPGroupSubgroupLevel K)
        (cyclicPGroupSubgroupLevel H) : ℕ) : ℤ) * z := by
  change (p ^ cyclicIntResExp i j (cyclicPGroupSubgroupLevel K)
    (cyclicPGroupSubgroupLevel H)) • z = _; rw [nsmul_eq_mul]

/-- Pointwise formula for transfer on `cyclicIntMackey p k i j`. -/
@[simp, grind =] theorem cyclicIntMackey_tr_apply (k i j : ℕ)
    {K H : Subgroup (Multiplicative (ZMod (p ^ k)))} (h : K ≤ H) (z : ℤ) :
    ((cyclicIntMackey p k i j).tr h z : ℤ) =
      ((p ^ cyclicIntTrExp i j (cyclicPGroupSubgroupLevel K)
        (cyclicPGroupSubgroupLevel H) : ℕ) : ℤ) * z := by
  change (p ^ cyclicIntTrExp i j (cyclicPGroupSubgroupLevel K)
    (cyclicPGroupSubgroupLevel H)) • z = _; rw [nsmul_eq_mul]

/-- Conjugation on `cyclicIntMackey p k i j` is the identity map. -/
@[simp, grind =] theorem cyclicIntMackey_conj_apply (k i j : ℕ)
    {H K : Subgroup (Multiplicative (ZMod (p ^ k)))} (g : Multiplicative (ZMod (p ^ k)))
    (h : H.map (MulAut.conj g).toMonoidHom = K) (z : ℤ) :
    ((cyclicIntMackey p k i j).conj g h z : ℤ) = z := rfl

/-- Every `cyclicIntMackey p k i j` is a cohomological Mackey functor. -/
theorem isCohomological_cyclicIntMackey (k i j : ℕ) :
    (cyclicIntMackey p k i j).IsCohomological := by
  intro K H h
  refine LinearMap.ext fun (z : ℤ) ↦ ?_
  change ((cyclicIntMackey p k i j).tr h ((cyclicIntMackey p k i j).res h z) : ℤ) =
    K.relIndex H • z
  rw [cyclicIntMackey_res_apply, cyclicIntMackey_tr_apply, relIndex_eq_pow_level_sub h,
    nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← pow_add, add_comm,
    cyclicIntResExp_add_cyclicIntTrExp]

/-- Multi-step restriction formula on `cyclicPGroupSubgroup p k m ≤ cyclicPGroupSubgroup p k n`
for `m ≤ n ≤ k`. -/
theorem cyclicIntMackey_res_apply_subgroups {k i j m n : ℕ} (hmn : m ≤ n) (hn : n ≤ k) (z : ℤ) :
    ((cyclicIntMackey p k i j).res (cyclicPGroupSubgroup_mono hmn) z : ℤ) =
      ((p ^ cyclicIntResExp i j m n : ℕ) : ℤ) * z := by
  rw [cyclicIntMackey_res_apply, cyclicPGroupSubgroupLevel_cyclicPGroupSubgroup (hmn.trans hn),
    cyclicPGroupSubgroupLevel_cyclicPGroupSubgroup hn]

/-- Multi-step transfer formula on `cyclicPGroupSubgroup p k m ≤ cyclicPGroupSubgroup p k n`
for `m ≤ n ≤ k`. -/
theorem cyclicIntMackey_tr_apply_subgroups {k i j m n : ℕ} (hmn : m ≤ n) (hn : n ≤ k) (z : ℤ) :
    ((cyclicIntMackey p k i j).tr (cyclicPGroupSubgroup_mono hmn) z : ℤ) =
      ((p ^ cyclicIntTrExp i j m n : ℕ) : ℤ) * z := by
  rw [cyclicIntMackey_tr_apply, cyclicPGroupSubgroupLevel_cyclicPGroupSubgroup (hmn.trans hn),
    cyclicPGroupSubgroupLevel_cyclicPGroupSubgroup hn]

/-- Single-step restriction formula on `C_{p^m} ≤ C_{p^{m+1}}` (`m < k`): multiplication by `p`
when `j ≤ m < i`, and identity otherwise. -/
theorem cyclicIntMackey_res_step {k i j m : ℕ} (hm : m < k) (z : ℤ) :
    ((cyclicIntMackey p k i j).res (cyclicPGroupSubgroup_mono (Nat.le_succ m)) z : ℤ) =
      if j ≤ m ∧ m < i then (p : ℤ) * z else z := by
  rw [cyclicIntMackey_res_apply_subgroups (Nat.le_succ m) hm, cyclicIntResExp_succ]
  split_ifs <;> (simp; rfl)

/-- Single-step transfer formula on `C_{p^m} ≤ C_{p^{m+1}}` (`m < k`): identity when `j ≤ m < i`,
and multiplication by `p` otherwise. -/
theorem cyclicIntMackey_tr_step {k i j m : ℕ} (hm : m < k) (z : ℤ) :
    ((cyclicIntMackey p k i j).tr (cyclicPGroupSubgroup_mono (Nat.le_succ m)) z : ℤ) =
      if j ≤ m ∧ m < i then z else (p : ℤ) * z := by
  rw [cyclicIntMackey_tr_apply_subgroups (Nat.le_succ m) hm, cyclicIntTrExp_succ]
  split_ifs <;> (simp; rfl)

/-- Restriction step in the lower regime `m < j` is the identity. -/
theorem cyclicIntMackey_res_step_of_lt {k i j m : ℕ} (hm : m < k) (hmj : m < j) (z : ℤ) :
    ((cyclicIntMackey p k i j).res (cyclicPGroupSubgroup_mono (Nat.le_succ m)) z : ℤ) = z := by
  rw [cyclicIntMackey_res_step hm]; split_ifs <;> first | rfl | omega

/-- Restriction step in the middle regime `j ≤ m < i` is multiplication by `p`. -/
theorem cyclicIntMackey_res_step_of_mem {k i j m : ℕ} (hm : m < k) (hjm : j ≤ m) (hmi : m < i)
    (z : ℤ) :
    ((cyclicIntMackey p k i j).res (cyclicPGroupSubgroup_mono (Nat.le_succ m)) z : ℤ) =
      (p : ℤ) * z := by
  rw [cyclicIntMackey_res_step hm]; split_ifs <;> first | rfl | omega

/-- Restriction step in the upper regime `i ≤ m` is the identity. -/
theorem cyclicIntMackey_res_step_of_ge {k i j m : ℕ} (hm : m < k) (him : i ≤ m) (z : ℤ) :
    ((cyclicIntMackey p k i j).res (cyclicPGroupSubgroup_mono (Nat.le_succ m)) z : ℤ) = z := by
  rw [cyclicIntMackey_res_step hm]; split_ifs <;> first | rfl | omega

/-- Transfer step in the lower regime `m < j` is multiplication by `p`. -/
theorem cyclicIntMackey_tr_step_of_lt {k i j m : ℕ} (hm : m < k) (hmj : m < j) (z : ℤ) :
    ((cyclicIntMackey p k i j).tr (cyclicPGroupSubgroup_mono (Nat.le_succ m)) z : ℤ) =
      (p : ℤ) * z := by
  rw [cyclicIntMackey_tr_step hm]; split_ifs <;> first | rfl | omega

/-- Transfer step in the middle regime `j ≤ m < i` is the identity. -/
theorem cyclicIntMackey_tr_step_of_mem {k i j m : ℕ} (hm : m < k) (hjm : j ≤ m) (hmi : m < i)
    (z : ℤ) :
    ((cyclicIntMackey p k i j).tr (cyclicPGroupSubgroup_mono (Nat.le_succ m)) z : ℤ) = z := by
  rw [cyclicIntMackey_tr_step hm]; split_ifs <;> first | rfl | omega

/-- Transfer step in the upper regime `i ≤ m` is multiplication by `p`. -/
theorem cyclicIntMackey_tr_step_of_ge {k i j m : ℕ} (hm : m < k) (him : i ≤ m) (z : ℤ) :
    ((cyclicIntMackey p k i j).tr (cyclicPGroupSubgroup_mono (Nat.le_succ m)) z : ℤ) =
      (p : ℤ) * z := by
  rw [cyclicIntMackey_tr_step hm]; split_ifs <;> first | rfl | omega

/-- Diagonal collapse: `cyclicIntMackey p k i i = MackeyFunctor.const ℤ _ ℤ`. -/
@[simp, grind =] theorem cyclicIntMackey_diag (k i : ℕ) :
    cyclicIntMackey p k i i = MackeyFunctor.const ℤ (Multiplicative (ZMod (p ^ k))) ℤ :=
  mackeyFunctor_int_eq _ _ rfl rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)
    (fun _ _ hle ↦ heq_of_eq <| int_linearMap_eq_of_apply fun z ↦
      (cyclicIntMackey_res_apply k i i hle z).trans (by simp; rfl))
    (fun _ _ hle ↦ heq_of_eq <| int_linearMap_eq_of_apply fun z ↦
      (cyclicIntMackey_tr_apply k i i hle z).trans <| by
        rw [cyclicIntTrExp_diag, ← relIndex_eq_pow_level_sub hle, ← nsmul_eq_mul]; rfl)
    (fun _ _ _ _ ↦ HEq.rfl)

/-- Dual collapse: for `k ≤ i`, `cyclicIntMackey p k i 0 = MackeyFunctor.constDual ℤ _ ℤ`. -/
theorem cyclicIntMackey_dual {k i : ℕ} (hki : k ≤ i) :
    cyclicIntMackey p k i 0 = MackeyFunctor.constDual ℤ (Multiplicative (ZMod (p ^ k))) ℤ :=
  mackeyFunctor_int_eq _ _ rfl rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)
    (fun _ H hle ↦ heq_of_eq <| int_linearMap_eq_of_apply fun z ↦
      (cyclicIntMackey_res_apply k i 0 hle z).trans <| by
        rw [cyclicIntResExp_zero_of_le ((cyclicPGroupSubgroupLevel_le H).trans hki),
          ← relIndex_eq_pow_level_sub hle, ← nsmul_eq_mul]; rfl)
    (fun _ H hle ↦ heq_of_eq <| int_linearMap_eq_of_apply fun z ↦
      (cyclicIntMackey_tr_apply k i 0 hle z).trans <| by
        rw [cyclicIntTrExp_zero_of_le ((cyclicPGroupSubgroupLevel_le H).trans hki), pow_zero,
          Nat.cast_one, one_mul]; rfl)
    (fun _ _ _ _ ↦ HEq.rfl)

end CyclicIntMackeyAPI
end CyclicIntMackey

/-! ### 3. Inclusion $\underline{\mathbb{Z}}(i + j, j) \hookrightarrow \underline{\mathbb{Z}}$ and
Quotient $\underline{B}_{i, j}$ -/

section CyclicQuotMackey

/-- Exponent `min i (m - j)` governing the cyclic quotient module
$\underline{B}_{i, j}(C_{p^m}) = \mathbb{Z}/p^{\min(i, m - j)}\mathbb{Z}$. -/
def cyclicQuotExp (i j m : ℕ) : ℕ := min i (m - j)

/-- Definitional formula for `cyclicQuotExp i j m`. -/
theorem cyclicQuotExp_def (i j m : ℕ) : cyclicQuotExp i j m = min i (m - j) := rfl

/-- When `m ≤ j`, `cyclicQuotExp i j m = 0`. -/
@[simp, grind =] theorem cyclicQuotExp_of_le {i j m : ℕ} (hmj : m ≤ j) :
    cyclicQuotExp i j m = 0 := by rw [cyclicQuotExp_def, Nat.sub_eq_zero_of_le hmj, Nat.min_zero]

/-- When `j ≤ m` and `m ≤ i + j`, `cyclicQuotExp i j m = m - j`. -/
@[simp, grind =] theorem cyclicQuotExp_of_mem {i j m : ℕ} (hjm : j ≤ m) (hmi : m ≤ i + j) :
    cyclicQuotExp i j m = m - j := by rw [cyclicQuotExp_def]; omega

/-- When `i + j ≤ m`, `cyclicQuotExp i j m = i`. -/
@[simp, grind =] theorem cyclicQuotExp_of_ge {i j m : ℕ} (him : i + j ≤ m) :
    cyclicQuotExp i j m = i := by rw [cyclicQuotExp_def]; omega

/-- Monotonicity of `cyclicQuotExp i j` in the level parameter. -/
theorem cyclicQuotExp_mono {i j m n : ℕ} (hmn : m ≤ n) :
    cyclicQuotExp i j m ≤ cyclicQuotExp i j n := by rw [cyclicQuotExp_def, cyclicQuotExp_def]; omega

/-- Exponent balance `cyclicQuotExp i j m + cyclicIntResExp (i + j) j m n = cyclicQuotExp i j n`
for `m ≤ n`. -/
theorem cyclicQuotExp_add_resExp {i j m n : ℕ} (hmn : m ≤ n) :
    cyclicQuotExp i j m + cyclicIntResExp (i + j) j m n = cyclicQuotExp i j n := by
  rw [cyclicQuotExp_def, cyclicQuotExp_def, cyclicIntResExp_eq_sub]; omega

/-- Transfer exponent balance for `m ≤ n`:
`cyclicQuotExp i j n + cyclicIntTrExp (i + j) j m n = cyclicQuotExp i j m + (n - m)`. -/
theorem cyclicQuotExp_add_trExp {i j m n : ℕ} (hmn : m ≤ n) :
    cyclicQuotExp i j n + cyclicIntTrExp (i + j) j m n = cyclicQuotExp i j m + (n - m) := by
  have h1 := cyclicQuotExp_add_resExp (i := i) (j := j) hmn
  have h2 := cyclicIntResExp_add_cyclicIntTrExp (i + j) j m n; omega

section QuotientConstructions
variable (p k i j : ℕ) [Fact p.Prime]

/-- Canonical inclusion $\underline{\mathbb{Z}}(i + j, j) \to \underline{\mathbb{Z}}$ on
`Multiplicative (ZMod (p ^ k))`, given at subgroup `H` of level `m` by multiplication by
`p ^ cyclicQuotExp i j m`. -/
noncomputable def cyclicIntMackeyIncl :
    MackeyFunctor.Hom (cyclicIntMackey p k (i + j) j)
      (MackeyFunctor.const ℤ (Multiplicative (ZMod (p ^ k))) ℤ) where
  app H := (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)) • LinearMap.id
  naturality_res {K H} h := by
    have hKH := cyclicPGroupSubgroupLevel_le_iff.mpr h
    refine LinearMap.ext fun (z : ℤ) ↦ ?_
    have hres := cyclicIntMackey_res_apply (p := p) k (i + j) j h z
    exact (@nsmul_eq_mul ℤ _ (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))
        ((cyclicIntMackey p k (i + j) j).res h z)).trans <| by
      rw [hres, ← mul_assoc, ← Nat.cast_mul, ← pow_add, cyclicQuotExp_add_resExp hKH]
      exact (@nsmul_eq_mul ℤ _ (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)) z).symm
  naturality_tr {K H} h := by
    have hKH := cyclicPGroupSubgroupLevel_le_iff.mpr h
    refine LinearMap.ext fun (z : ℤ) ↦ ?_
    have htr := cyclicIntMackey_tr_apply (p := p) k (i + j) j h z
    exact (@nsmul_eq_mul ℤ _ (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))
        ((cyclicIntMackey p k (i + j) j).tr h z)).trans <| by
      rw [htr, ← mul_assoc, ← Nat.cast_mul, ← pow_add, cyclicQuotExp_add_trExp hKH, add_comm,
        pow_add, Nat.cast_mul, mul_assoc, ← relIndex_eq_pow_level_sub h,
        ← @nsmul_eq_mul ℤ _ (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K)) z,
        ← @nsmul_eq_mul ℤ _ (K.relIndex H)]
      rfl
  naturality_conj _ h := by cases eq_of_map_conj_eq_comm h; rfl

/-- Pointwise evaluation of `(cyclicIntMackeyIncl p k i j).app H`. -/
@[simp, grind =] theorem cyclicIntMackeyIncl_app_apply
    (H : Subgroup (Multiplicative (ZMod (p ^ k)))) (z : ℤ) :
    ((cyclicIntMackeyIncl p k i j).app H z : ℤ) =
      ((p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H) : ℕ) : ℤ) * z := by
  change (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)) • z = _; rw [nsmul_eq_mul]

/-- The canonical inclusion `cyclicIntMackeyIncl p k i j` is injective at every subgroup `H`. -/
theorem cyclicIntMackeyIncl_injective (H : Subgroup (Multiplicative (ZMod (p ^ k)))) :
    Function.Injective ((cyclicIntMackeyIncl p k i j).app H) := fun x y hxy ↦ by
  let x' : ℤ := x; let y' : ℤ := y
  have hne : ((p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H) : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hx : ((p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H) : ℕ) : ℤ) * x' =
      ((p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H) : ℕ) : ℤ) * y' :=
    (cyclicIntMackeyIncl_app_apply p k i j H x').symm.trans
      (hxy.trans (cyclicIntMackeyIncl_app_apply p k i j H y'))
  exact (mul_left_cancel₀ hne hx : x' = y')

/-- Restriction `ℤ`-linear map `ZMod (p ^ e_H) →ₗ[ℤ] ZMod (p ^ e_K)` for `cyclicQuotMackey`. -/
noncomputable def cyclicQuotResMap {K H : Subgroup (Multiplicative (ZMod (p ^ k)))} (h : K ≤ H) :
    ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)) →ₗ[ℤ]
      ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K)) :=
  (ZMod.castHom (pow_dvd_pow p (cyclicQuotExp_mono (cyclicPGroupSubgroupLevel_le_iff.mpr h)))
    (ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K)))).toIntLinearMap

/-- Transfer `ℤ`-linear map `ZMod (p ^ e_K) →ₗ[ℤ] ZMod (p ^ e_H)` for `cyclicQuotMackey`,
multiplying lifts by `p ^ (level H - level K)`. -/
noncomputable def cyclicQuotTrMap {K H : Subgroup (Multiplicative (ZMod (p ^ k)))} (h : K ≤ H) :
    ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K)) →ₗ[ℤ]
      ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)) where
  toFun := AddMonoidHom.liftOfRightInverse
    (Int.castAddHom (ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))))
    (fun x : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K)) ↦ (x.val : ℤ))
    (fun x ↦ by
      have : NeZero (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K)) :=
        ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      simp)
    ⟨(p ^ (cyclicPGroupSubgroupLevel H - cyclicPGroupSubgroupLevel K)) •
      Int.castAddHom (ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))), by
      intro z hz
      have hKH := cyclicPGroupSubgroupLevel_le_iff.mpr h
      have hdiv : ((p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K) : ℕ) : ℤ) ∣ z :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd z _).mp hz
      change (p ^ (cyclicPGroupSubgroupLevel H - cyclicPGroupSubgroupLevel K)) •
        (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) = 0
      rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hle : cyclicQuotExp i j (cyclicPGroupSubgroupLevel H) ≤
          (cyclicPGroupSubgroupLevel H - cyclicPGroupSubgroupLevel K) +
            cyclicQuotExp i j (cyclicPGroupSubgroupLevel K) := by
        have := cyclicQuotExp_add_trExp (i := i) (j := j) hKH; omega
      exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hle)).trans
        (by rw [pow_add, Nat.cast_mul]; exact mul_dvd_mul_left _ hdiv)⟩
  map_add' := map_add _
  map_smul' r x := by
    change (AddMonoidHom.liftOfRightInverse _ _ _ _) (r • x) = r • _; exact map_zsmul _ r x

/-- Conjugation `ℤ`-linear map `ZMod (p ^ e_H) →ₗ[ℤ] ZMod (p ^ e_K)` for `cyclicQuotMackey` along
`g H g⁻¹ = K`. -/
noncomputable def cyclicQuotConjMap {H K : Subgroup (Multiplicative (ZMod (p ^ k)))}
    (g : Multiplicative (ZMod (p ^ k))) (h : H.map (MulAut.conj g).toMonoidHom = K) :
    ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)) →ₗ[ℤ]
      ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K)) :=
  (ZMod.castHom (by rw [eq_of_map_conj_eq_comm h])
    (ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K)))).toIntLinearMap

private lemma cyclicQuotResMap_intCast {K H : Subgroup (Multiplicative (ZMod (p ^ k)))}
    (h : K ≤ H) (z : ℤ) :
    cyclicQuotResMap p k i j h (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) =
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) := by
  change ZMod.castHom (pow_dvd_pow p (cyclicQuotExp_mono (cyclicPGroupSubgroupLevel_le_iff.mpr h)))
    (ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) (z : ZMod _) = _
  rw [map_intCast]

private lemma cyclicQuotTrMap_intCast {K H : Subgroup (Multiplicative (ZMod (p ^ k)))}
    (h : K ≤ H) (z : ℤ) :
    cyclicQuotTrMap p k i j h (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) =
      ((p ^ (cyclicPGroupSubgroupLevel H - cyclicPGroupSubgroupLevel K) : ℕ) :
        ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) * (z : ZMod _) := by
  dsimp only [cyclicQuotTrMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z).trans (nsmul_eq_mul _ _)

private lemma cyclicQuotConjMap_intCast {H K : Subgroup (Multiplicative (ZMod (p ^ k)))}
    (g : Multiplicative (ZMod (p ^ k))) (h : H.map (MulAut.conj g).toMonoidHom = K) (z : ℤ) :
    cyclicQuotConjMap p k i j g h
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) =
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) := by
  change ZMod.castHom (by rw [eq_of_map_conj_eq_comm h])
    (ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) (z : ZMod _) = _
  rw [map_intCast]

/-- Quotient Mackey functor $\underline{B}_{i, j} = \underline{\mathbb{Z}} /
\underline{\mathbb{Z}}(i + j, j)$ on `Multiplicative (ZMod (p ^ k))` for prime `p` and arbitrary
`i, j : ℕ`: value at level `m` is `ZMod (p ^ min i (m - j))`, restrictions are canonical quotient
maps `ZMod.castHom`, transfers multiply by `p ^ (level H - level K)`, and conjugation is trivial. -/
noncomputable def cyclicQuotMackey : MackeyFunctor ℤ (Multiplicative (ZMod (p ^ k))) where
  obj H := ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))
  res h := cyclicQuotResMap p k i j h; tr h := cyclicQuotTrMap p k i j h
  conj g h := cyclicQuotConjMap p k i j g h
  res_refl _ := by exact zmod_pow_linearMap_ext fun z ↦ cyclicQuotResMap_intCast p k i j le_rfl z
  res_comp _ _ := by
    exact zmod_pow_linearMap_ext fun z ↦ by
      simp only [LinearMap.comp_apply, cyclicQuotResMap_intCast]
  tr_refl _ := by exact zmod_pow_linearMap_ext fun z ↦ by simp [cyclicQuotTrMap_intCast]
  tr_comp {J K H} hJK hKH := by
    have h₁₂ := cyclicPGroupSubgroupLevel_le_iff.mpr hJK
    have h₂₃ := cyclicPGroupSubgroupLevel_le_iff.mpr hKH
    refine zmod_pow_linearMap_ext fun z ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [cyclicQuotTrMap_intCast, ← Int.cast_natCast, ← Int.cast_mul, cyclicQuotTrMap_intCast,
      cyclicQuotTrMap_intCast, Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      ← pow_add]
    congr 3; omega
  conj_one _ h := by exact zmod_pow_linearMap_ext fun z ↦ cyclicQuotConjMap_intCast p k i j 1 h z
  conj_mul _ _ _ _ _ := by
    exact zmod_pow_linearMap_ext fun z ↦ by
      simp only [LinearMap.comp_apply, cyclicQuotConjMap_intCast]
  conj_mem _ h := by exact zmod_pow_linearMap_ext fun z ↦ cyclicQuotConjMap_intCast p k i j _ h z
  conj_res _ _ _ _ _ := by
    exact zmod_pow_linearMap_ext fun z ↦ by
      simp only [LinearMap.comp_apply, cyclicQuotConjMap_intCast, cyclicQuotResMap_intCast]
  conj_tr _ _ hK hH _ := by
    cases eq_of_map_conj_eq_comm hK; cases eq_of_map_conj_eq_comm hH
    refine zmod_pow_linearMap_ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, cyclicQuotConjMap_intCast]
    rw [cyclicQuotTrMap_intCast, ← Int.cast_natCast, ← Int.cast_mul, cyclicQuotConjMap_intCast,
      Int.cast_mul, Int.cast_natCast]
  mackey {H K L} hHL hKL := by
    classical
    let _ : Fintype (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) :=
      Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    refine zmod_pow_linearMap_ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [cyclicQuotTrMap_intCast, ← Int.cast_natCast, ← Int.cast_mul, cyclicQuotResMap_intCast,
      Int.cast_mul, Int.cast_natCast]
    have hterm : ∀ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
        cyclicQuotTrMap p k i j
          (inf_le_left : K ⊓ H.map (MulAut.conj ((Quotient.out D : L) :
            Multiplicative (ZMod (p ^ k)))).toMonoidHom ≤ K)
          (cyclicQuotConjMap p k i j ((Quotient.out D : L) : Multiplicative (ZMod (p ^ k)))
            (map_conj_inf_map_conj_inv_eq H K _)
            (cyclicQuotResMap p k i j
              (inf_le_left : H ⊓ K.map (MulAut.conj ((Quotient.out D : L) :
                Multiplicative (ZMod (p ^ k)))⁻¹).toMonoidHom ≤ H)
              (z : ZMod _))) =
          ((p ^ (cyclicPGroupSubgroupLevel K - cyclicPGroupSubgroupLevel (K ⊓ H)) : ℕ) :
            ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) * (z : ZMod _) := fun D ↦ by
      rw [cyclicQuotResMap_intCast, cyclicQuotConjMap_intCast, cyclicQuotTrMap_intCast,
        map_conj_eq_self_comm]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    have hidx := index_eq_card_doubleCoset_mul_relIndex H K L hKL
    rw [Nat.card_eq_fintype_card, relIndex_eq_pow_level_sub hHL,
      relIndex_eq_pow_level_sub (inf_le_left : K ⊓ H ≤ K)] at hidx
    rw [← hidx]

/-- Underlying module of `cyclicQuotMackey p k i j` at a subgroup `H`. -/
theorem cyclicQuotMackey_obj (H : Subgroup (Multiplicative (ZMod (p ^ k)))) :
    (cyclicQuotMackey p k i j).obj H =
      ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)) := rfl

/-- Evaluation of restriction on `cyclicQuotMackey p k i j` at integer casts. -/
@[simp, grind =] theorem cyclicQuotMackey_res_intCast
    {K H : Subgroup (Multiplicative (ZMod (p ^ k)))} (h : K ≤ H) (z : ℤ) :
    ((cyclicQuotMackey p k i j).res h
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) :
        ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) =
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) :=
  cyclicQuotResMap_intCast p k i j h z

/-- Evaluation of transfer on `cyclicQuotMackey p k i j` at integer casts. -/
@[simp, grind =] theorem cyclicQuotMackey_tr_intCast
    {K H : Subgroup (Multiplicative (ZMod (p ^ k)))} (h : K ≤ H) (z : ℤ) :
    ((cyclicQuotMackey p k i j).tr h
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) :
        ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) =
      ((p ^ (cyclicPGroupSubgroupLevel H - cyclicPGroupSubgroupLevel K) : ℕ) :
        ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) * (z : ZMod _) :=
  cyclicQuotTrMap_intCast p k i j h z

/-- Evaluation of conjugation on `cyclicQuotMackey p k i j` at integer casts. -/
@[simp, grind =] theorem cyclicQuotMackey_conj_intCast
    {H K : Subgroup (Multiplicative (ZMod (p ^ k)))} (g : Multiplicative (ZMod (p ^ k)))
    (h : H.map (MulAut.conj g).toMonoidHom = K) (z : ℤ) :
    ((cyclicQuotMackey p k i j).conj g h
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) :
        ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) =
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) :=
  cyclicQuotConjMap_intCast p k i j g h z

/-- Canonical quotient projection $\underline{\mathbb{Z}} \twoheadrightarrow \underline{B}_{i, j}$
given levelwise by `Int.cast`. -/
noncomputable def cyclicQuotMackeyProj :
    MackeyFunctor.Hom (MackeyFunctor.const ℤ (Multiplicative (ZMod (p ^ k))) ℤ)
      (cyclicQuotMackey p k i j) where
  app H :=
    (Int.castRingHom (ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)))).toIntLinearMap
  naturality_res {K H} h := LinearMap.ext fun (z : ℤ) ↦
    (cyclicQuotMackey_res_intCast p k i j h z).symm
  naturality_tr {K H} h := LinearMap.ext fun (z : ℤ) ↦ by
    change (((K.relIndex H • z : ℤ) :
        ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)))) =
      ((cyclicQuotMackey p k i j).tr h
        (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) :
          ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)))
    rw [cyclicQuotMackey_tr_intCast, relIndex_eq_pow_level_sub h, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast]; rfl
  naturality_conj {H K} g h := LinearMap.ext fun (z : ℤ) ↦
    (cyclicQuotMackey_conj_intCast p k i j g h z).symm

/-- Pointwise evaluation of `(cyclicQuotMackeyProj p k i j).app H` is `Int.cast`. -/
@[simp, grind =] theorem cyclicQuotMackeyProj_app_apply
    (H : Subgroup (Multiplicative (ZMod (p ^ k)))) (z : ℤ) :
    ((cyclicQuotMackeyProj p k i j).app H z :
      ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) =
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) := rfl

/-- The canonical projection `cyclicQuotMackeyProj p k i j` is surjective at every subgroup `H`. -/
theorem cyclicQuotMackeyProj_surjective (H : Subgroup (Multiplicative (ZMod (p ^ k)))) :
    Function.Surjective ((cyclicQuotMackeyProj p k i j).app H) := by
  have : NeZero (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact zmod_intCast_surjective _

/-- Levelwise exactness of $0 \to \underline{\mathbb{Z}}(i + j, j) \to \underline{\mathbb{Z}} \to
\underline{B}_{i, j} \to 0$ at every subgroup `H`. -/
theorem cyclicQuotMackey_exact (H : Subgroup (Multiplicative (ZMod (p ^ k)))) :
    Function.Exact ((cyclicIntMackeyIncl p k i j).app H)
      ((cyclicQuotMackeyProj p k i j).app H) := by
  intro (z : ℤ)
  have h0 : ((cyclicQuotMackeyProj p k i j).app H z = 0) ↔
      ((z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) = 0) := Iff.rfl
  rw [h0, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨q, cyclicIntMackeyIncl_app_apply p k i j H q⟩
  · rintro ⟨(q : ℤ), hq⟩
    have hq' : ((cyclicIntMackeyIncl p k i j).app H q : ℤ) = z := hq
    exact ⟨q, (cyclicIntMackeyIncl_app_apply p k i j H q).symm.trans hq' |>.symm⟩

/-- Every quotient Mackey functor `cyclicQuotMackey p k i j` is cohomological. -/
theorem isCohomological_cyclicQuotMackey : (cyclicQuotMackey p k i j).IsCohomological := by
  intro K H h
  refine zmod_pow_linearMap_ext fun z ↦ ?_
  change ((cyclicQuotMackey p k i j).tr h
    ((cyclicQuotMackey p k i j).res h
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)))) :
      ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H))) =
    K.relIndex H • (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel H)))
  rw [cyclicQuotMackey_res_intCast, cyclicQuotMackey_tr_intCast, relIndex_eq_pow_level_sub h,
    nsmul_eq_mul]; rfl

/-- Cardinality of `(cyclicQuotMackey p k i j).obj (cyclicPGroupSubgroup p k m)` is
`p ^ min i (m - j)` for `m ≤ k`. -/
@[simp, grind =] theorem natCard_cyclicQuotMackey_obj {m : ℕ} (hm : m ≤ k) :
    Nat.card ((cyclicQuotMackey p k i j).obj (cyclicPGroupSubgroup p k m)) =
      p ^ min i (m - j) := by
  have : NeZero (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel (cyclicPGroupSubgroup p k m))) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [cyclicQuotMackey_obj, Nat.card_eq_fintype_card, ZMod.card,
    cyclicPGroupSubgroupLevel_cyclicPGroupSubgroup hm, cyclicQuotExp_def]

/-- Vanishing of `cyclicQuotMackey p k i j` at every subgroup `H` with `level H ≤ j`. -/
theorem subsingleton_cyclicQuotMackey_obj {H : Subgroup (Multiplicative (ZMod (p ^ k)))}
    (hH : cyclicPGroupSubgroupLevel H ≤ j) :
    Subsingleton ((cyclicQuotMackey p k i j).obj H) := by
  rw [cyclicQuotMackey_obj, cyclicQuotExp_of_le hH, pow_zero]; infer_instance

/-- Explicit `ℤ`-linear equivalence realized by restriction on `cyclicQuotMackey p k i j` between
subgroups `C_{p^m} ≤ C_{p^n}` when `i + j ≤ m ≤ n ≤ k`. -/
noncomputable def cyclicQuotMackeyResEquiv {m n : ℕ} (him : i + j ≤ m) (hmn : m ≤ n) (hn : n ≤ k) :
    (cyclicQuotMackey p k i j).obj (cyclicPGroupSubgroup p k n) ≃ₗ[ℤ]
      (cyclicQuotMackey p k i j).obj (cyclicPGroupSubgroup p k m) :=
  let invRingHom := ZMod.castHom (by
    rw [cyclicPGroupSubgroupLevel_cyclicPGroupSubgroup (hmn.trans hn),
      cyclicPGroupSubgroupLevel_cyclicPGroupSubgroup hn,
      cyclicQuotExp_of_ge him, cyclicQuotExp_of_ge (him.trans hmn)])
    (ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel (cyclicPGroupSubgroup p k n))))
  LinearEquiv.ofLinearMap
    ((cyclicQuotMackey p k i j).res (cyclicPGroupSubgroup_mono hmn))
    invRingHom.toIntLinearMap
    (by
      refine zmod_pow_linearMap_ext fun z ↦ ?_
      change ((cyclicQuotMackey p k i j).res (cyclicPGroupSubgroup_mono hmn)
        (invRingHom (z : ZMod _)) : ZMod _) = (z : ZMod _)
      rw [map_intCast, cyclicQuotMackey_res_intCast])
    (by
      refine zmod_pow_linearMap_ext fun z ↦ ?_
      change invRingHom ((cyclicQuotMackey p k i j).res (cyclicPGroupSubgroup_mono hmn)
        (z : ZMod _)) = (z : ZMod _)
      rw [cyclicQuotMackey_res_intCast, map_intCast])

/-- Forward evaluation of `cyclicQuotMackeyResEquiv` agrees with `.res`. -/
@[simp, grind =] theorem cyclicQuotMackeyResEquiv_apply {m n : ℕ} (him : i + j ≤ m) (hmn : m ≤ n)
    (hn : n ≤ k) (x : (cyclicQuotMackey p k i j).obj (cyclicPGroupSubgroup p k n)) :
    cyclicQuotMackeyResEquiv p k i j him hmn hn x =
      (cyclicQuotMackey p k i j).res (cyclicPGroupSubgroup_mono hmn) x := rfl

/-- Restriction on `cyclicQuotMackey p k i j` is bijective on `C_{p^m} ≤ C_{p^n}` when
`i + j ≤ m ≤ n ≤ k`. -/
theorem cyclicQuotMackey_res_bijective {m n : ℕ} (him : i + j ≤ m) (hmn : m ≤ n) (hn : n ≤ k) :
    Function.Bijective ((cyclicQuotMackey p k i j).res (cyclicPGroupSubgroup_mono hmn)) :=
  (cyclicQuotMackeyResEquiv p k i j him hmn hn).bijective

/-- Restriction on `cyclicQuotMackey p k i j` is injective on `C_{p^m} ≤ C_{p^n}` when
`i + j ≤ m ≤ n ≤ k`. -/
theorem cyclicQuotMackey_res_injective {m n : ℕ} (him : i + j ≤ m) (hmn : m ≤ n) (hn : n ≤ k) :
    Function.Injective ((cyclicQuotMackey p k i j).res (cyclicPGroupSubgroup_mono hmn)) :=
  (cyclicQuotMackey_res_bijective p k i j him hmn hn).1

end QuotientConstructions

section NontrivialWitnesses

/-- `[Nontrivial]` witness: $\underline{B}_{2, 0}(C_{3^2}) \cong \mathbb{Z}/9\mathbb{Z}$ is
nontrivial. -/
theorem nontrivial_cyclicQuotMackey_two_zero_top :
    Nontrivial ((cyclicQuotMackey 3 2 2 0).obj ⊤) := by
  rw [cyclicQuotMackey_obj, cyclicPGroupSubgroupLevel_top, cyclicQuotExp_of_ge (by omega)]
  exact ⟨⟨0, 1, by decide⟩⟩

/-- `[Nontrivial]` witness: $\underline{B}_{1, 0}(C_{3^2}) \cong \mathbb{Z}/3\mathbb{Z}$ is
nontrivial. -/
theorem nontrivial_cyclicQuotMackey_one_zero_top :
    Nontrivial ((cyclicQuotMackey 3 2 1 0).obj ⊤) := by
  rw [cyclicQuotMackey_obj, cyclicPGroupSubgroupLevel_top, cyclicQuotExp_of_ge (by omega)]
  exact ⟨⟨0, 1, by decide⟩⟩

/-- `[Nontrivial]` witness: $\underline{B}_{1, 1}(C_{3^2}) \cong \mathbb{Z}/3\mathbb{Z}$ is
nontrivial. -/
theorem nontrivial_cyclicQuotMackey_one_one_top :
    Nontrivial ((cyclicQuotMackey 3 2 1 1).obj ⊤) := by
  rw [cyclicQuotMackey_obj, cyclicPGroupSubgroupLevel_top, cyclicQuotExp_of_ge (by omega)]
  exact ⟨⟨0, 1, by decide⟩⟩

end NontrivialWitnesses
end CyclicQuotMackey

end AlgebraicTopology
