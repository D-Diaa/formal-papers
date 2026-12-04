module

public import PaperLib.GroupTheory.Equations.Overgroup
public import TauCeti.GroupTheory.FreeGroup.EqIneqSystem.Basic

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.PushoutI

/-!
# Algebraically Closed Groups, Existentially Closed Groups, and Scott's Theorem

Building on B. H. Neumann's coordinate-group criterion and F. Levin's positive-exponent wreath
theorem (`PaperLib.GroupTheory.Equations.Overgroup`), this module formalizes consistency of
finite equation-inequation systems over a group, B. H. Neumann's equivalence between algebraically
closed and existentially closed groups, their structural simplicity and rootability, and W. R.
Scott's 1951 embedding theorem:

1. **Consistency, algebraically closed groups, and existentially closed groups**:
   `TauCeti.EqIneqSystem.IsConsistentOver`, `Group.IsAlgebraicallyClosed`, and
   `Group.IsExistentiallyClosed` formalize consistency and closedness over `G`, with B. H.
   Neumann's equivalence `Group.isExistentiallyClosed_iff_isAlgebraicallyClosed` proved via
   `orderOf_commutator_inl_inr_ofAdd_one` and iterated HNN conjugacy extensions.
2. **Structural properties and concrete non-examples**:
   Every algebraically closed group is divisible (`IsAlgebraicallyClosed.exists_pow_eq`), realizes
   conjugacy iff element orders agree (`IsAlgebraicallyClosed.isConj_iff_orderOf_eq`), contains
   elements of every finite order `m ≥ 1` (`IsAlgebraicallyClosed.exists_orderOf_eq`), is infinite,
   simple (`IsAlgebraicallyClosed.isSimpleGroup`), nonabelian, and centerless, whereas
   `Multiplicative ℚ`, finite groups (`Equiv.Perm (Fin 3)`), and free groups are not.
3. **Scott's embedding theorem and existence of algebraically closed groups**:
   Indexing all consistent finite equation-inequation systems over `G : Type u` within `Type u`,
   amalgamating witnessing overgroups simultaneously via `Monoid.PushoutI`, and passing to the
   `ℕ`-indexed directed group colimit embeds `G` into an existentially and algebraically closed
   group `G* : Type u` (`exists_embedding_isExistentiallyClosed`,
   `exists_embedding_isAlgebraicallyClosed`) and proving `exists_isAlgebraicallyClosed`.

## Main declarations

* `TauCeti.EqIneqSystem.IsConsistentOver`, `TauCeti.EqIneqSystem.isConsistentOver_empty`,
  `TauCeti.EqIneqSystem.not_isConsistentOver_one_ineq`
* `Group.IsAlgebraicallyClosed`, `Group.IsExistentiallyClosed`,
  `Group.orderOf_commutator_inl_inr_ofAdd_one`,
  `Group.isExistentiallyClosed_iff_isAlgebraicallyClosed`,
  `Group.isAlgebraicallyClosed_iff_forall_finite`, `Group.isExistentiallyClosed_iff_forall_finite`
* `Group.IsAlgebraicallyClosed.exists_pow_eq`, `Group.IsAlgebraicallyClosed.isConj_iff_orderOf_eq`,
  `Group.IsAlgebraicallyClosed.exists_orderOf_eq`, `Group.IsAlgebraicallyClosed.infinite`,
  `Group.IsAlgebraicallyClosed.isSimpleGroup`, `Group.IsAlgebraicallyClosed.exists_not_commute`,
  `Group.IsAlgebraicallyClosed.center_eq_bot`
* `Group.exists_embedding_isExistentiallyClosed`, `Group.exists_embedding_isAlgebraicallyClosed`,
  `Group.exists_isExistentiallyClosed`, `Group.exists_isAlgebraicallyClosed`
* `Group.not_isAlgebraicallyClosed_of_isMulTorsionFree`,
  `Group.not_isAlgebraicallyClosed_multiplicative_rat`,
  `Group.not_isExistentiallyClosed_multiplicative_rat`, `Group.not_isAlgebraicallyClosed_of_finite`,
  `Group.not_isAlgebraicallyClosed_perm_fin_three`, `Group.not_isAlgebraicallyClosed_freeGroup`
-/

public section

open Monoid.Coprod Subgroup
open scoped commutatorElement

universe u v

/-! ### 1. Consistency, Algebraically Closed Groups, and Existentially Closed Groups -/

namespace TauCeti.EqIneqSystem

/-- A finite system `S : EqIneqSystem Y A` of equations and inequations is consistent over `(G, c)`
if `G` embeds injectively into a group `H` in the same universe carrying a solution `v : Y → H` of
`S` with respect to `ι ∘ c`. -/
def IsConsistentOver {Y A : Type*} (S : EqIneqSystem Y A) {G : Type u} [Group G]
    (c : A → G) : Prop :=
  ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : Y → H),
    Function.Injective ι ∧ S.IsSolution v (ι ∘ c)

/-- Definitional unfolding of `TauCeti.EqIneqSystem.IsConsistentOver`. -/
theorem isConsistentOver_def {Y A : Type*} (S : EqIneqSystem Y A) {G : Type u} [Group G]
    (c : A → G) : S.IsConsistentOver c = ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : Y → H),
      Function.Injective ι ∧ S.IsSolution v (ι ∘ c) := by rfl

@[simp, grind =]
theorem isConsistentOver_iff {Y A : Type*} {S : EqIneqSystem Y A} {G : Type u} [Group G]
    {c : A → G} : S.IsConsistentOver c ↔ ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : Y → H),
      Function.Injective ι ∧ S.IsSolution v (ι ∘ c) := by rfl

/-- Any solution already in `G` witnesses consistency over `G`. -/
theorem IsSolution.isConsistentOver {Y A : Type*} {S : EqIneqSystem Y A} {G : Type u} [Group G]
    {v : Y → G} {c : A → G} (h : S.IsSolution v c) : S.IsConsistentOver c :=
  ⟨G, inferInstance, .id G, v, Function.injective_id, h⟩

/-- The empty system is unconditionally consistent over `(G, c)`. -/
theorem isConsistentOver_empty (Y A : Type*) {G : Type u} [Group G] (c : A → G) :
    (empty Y A).IsConsistentOver c :=
  (isSolution_empty (fun _ ↦ (1 : G)) c).isConsistentOver

/-- **Negative consistency witness**: the system `(⟨[], [1]⟩ : EqIneqSystem Y A)` asserting the
contradictory inequation `1 ≠ 1` is inconsistent over every group `G` and coefficient map `c`
(in particular over nontrivial groups such as `Multiplicative ℤ`). -/
theorem not_isConsistentOver_one_ineq (Y A : Type*) {G : Type u} [Group G] (c : A → G) :
    ¬ (⟨[], [1]⟩ : EqIneqSystem Y A).IsConsistentOver c := by
  rintro ⟨H, _, ι, v, _, hsol⟩
  exact hsol.eval_ne_one List.mem_cons_self (map_one (eval v (ι ∘ c)))

end TauCeti.EqIneqSystem

namespace Group

open TauCeti TauCeti.GroupAlgGeom

/-- A group `G : Type u` is **algebraically closed** (Scott 1951, B. H. Neumann 1952) if `G` is
nontrivial and every finite purely equational system over `G` in finitely many variables that is
solvable in an overgroup of `G` already has a solution in `G`. -/
def IsAlgebraicallyClosed (G : Type u) [Group G] : Prop :=
  Nontrivial G ∧ ∀ (n : ℕ) (S : Set (GX G (ULift.{u} (Fin n)))),
    S.Finite → IsSolvableInOvergroup S → (V (.id G) S).Nonempty

/-- Definitional unfolding of `Group.IsAlgebraicallyClosed`. -/
theorem isAlgebraicallyClosed_def (G : Type u) [Group G] : IsAlgebraicallyClosed G =
    (Nontrivial G ∧ ∀ (n : ℕ) (S : Set (GX G (ULift.{u} (Fin n)))),
      S.Finite → IsSolvableInOvergroup S → (V (.id G) S).Nonempty) := by rfl

@[simp, grind =]
theorem isAlgebraicallyClosed_iff {G : Type u} [Group G] : IsAlgebraicallyClosed G ↔
    Nontrivial G ∧ ∀ (n : ℕ) (S : Set (GX G (ULift.{u} (Fin n)))),
      S.Finite → IsSolvableInOvergroup S → (V (.id G) S).Nonempty := by rfl

/-- Every algebraically closed group is nontrivial. -/
theorem IsAlgebraicallyClosed.nontrivial {G : Type u} [Group G] (hG : IsAlgebraicallyClosed G) :
    Nontrivial G := hG.1

/-- Equivalence of `Group.IsAlgebraicallyClosed` with solvability of finite systems over arbitrary
finite variable types `Y : Type u`. -/
theorem isAlgebraicallyClosed_iff_forall_finite {G : Type u} [Group G] :
    IsAlgebraicallyClosed G ↔
      Nontrivial G ∧ ∀ (Y : Type u) [Finite Y] (S : Set (GX G Y)),
        S.Finite → IsSolvableInOvergroup S → (V (.id G) S).Nonempty := by
  refine ⟨fun ⟨hnt, hAC⟩ ↦ ⟨hnt, fun Y _ S hSfin hSsolv ↦ ?_⟩, fun ⟨hnt, hAC⟩ ↦
    ⟨hnt, fun n S hSfin hSsolv ↦ hAC (ULift.{u} (Fin n)) S hSfin hSsolv⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Y
  let e' : Y ≃ ULift.{u} (Fin n) := e.trans Equiv.ulift.symm
  let σ : GX G Y →* GX G (ULift.{u} (Fin n)) := Monoid.Coprod.map (.id G) (FreeGroup.map e')
  have hsolv' : IsSolvableInOvergroup (σ '' S) := by
    obtain ⟨H, instH, ι, v, hι, hv⟩ := isSolvableInOvergroup_iff.mp hSsolv
    refine isSolvableInOvergroup_iff.mpr ⟨H, instH, ι, v ∘ e'.symm, hι, mem_V.mpr ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simp only [σ, eval_map, MonoidHom.comp_id]
    have hve : (v ∘ e'.symm) ∘ e' = v := funext fun y ↦ by simp
    rw [hve]; exact mem_V.mp hv w hw
  obtain ⟨v₀, hv₀⟩ := hAC n (σ '' S) (hSfin.image σ) hsolv'
  refine ⟨v₀ ∘ e', mem_V.mpr fun w hw ↦ ?_⟩
  simpa [σ, eval_map] using mem_V.mp hv₀ (σ w) ⟨w, hw, rfl⟩

/-- Solve any finite overgroup-solvable system in `G` over an arbitrary `[Finite Y]`. -/
theorem IsAlgebraicallyClosed.nonempty_V {G : Type u} [Group G] (hG : IsAlgebraicallyClosed G)
    {Y : Type u} [Finite Y] {S : Set (GX G Y)} (hS : S.Finite) (hsolv : IsSolvableInOvergroup S) :
    (V (.id G) S).Nonempty :=
  (isAlgebraicallyClosed_iff_forall_finite.mp hG).2 Y S hS hsolv

/-- Transport of `Group.IsAlgebraicallyClosed` across group isomorphisms. -/
theorem IsAlgebraicallyClosed.of_mulEquiv {G H : Type u} [Group G] [Group H]
    (hG : IsAlgebraicallyClosed G) (e : G ≃* H) : IsAlgebraicallyClosed H := by
  have : Nontrivial G := hG.1
  refine ⟨e.symm.surjective.nontrivial, fun n S hSfin hSsolv ↦ ?_⟩
  let σ : GX H (ULift.{u} (Fin n)) →* GX G (ULift.{u} (Fin n)) :=
    Monoid.Coprod.map e.symm.toMonoidHom (.id _)
  have hsolvG : IsSolvableInOvergroup (σ '' S) := by
    obtain ⟨K, instK, ι, v, hι, hv⟩ := isSolvableInOvergroup_iff.mp hSsolv
    refine isSolvableInOvergroup_iff.mpr
      ⟨K, instK, ι.comp e.toMonoidHom, v, hι.comp e.injective, mem_V.mpr ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hhom : (eval (ι.comp e.toMonoidHom) v).comp σ = eval ι v :=
      Monoid.Coprod.hom_ext (MonoidHom.ext fun h ↦ by simp [σ])
        (FreeGroup.ext_hom _ _ fun x ↦ by simp [σ])
    rw [← MonoidHom.comp_apply, hhom]; exact mem_V.mp hv w hw
  obtain ⟨vG, hvG⟩ := hG.2 n (σ '' S) (hSfin.image σ) hsolvG
  refine ⟨e ∘ vG, mem_V.mpr fun w hw ↦ ?_⟩
  have h1 := (congrArg e (mem_V.mp hvG (σ w) ⟨w, hw, rfl⟩)).trans (map_one e)
  have hhom : e.toMonoidHom.comp ((eval (.id G) vG).comp σ) = eval (.id H) (e ∘ vG) :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun h ↦ by simp [σ])
      (FreeGroup.ext_hom _ _ fun x ↦ by simp [σ])
  exact (DFunLike.congr_fun hhom w).symm.trans h1

/-- A group `G : Type u` is **existentially closed** if every finite system of equations and
inequations with parameters in `G` that is consistent over `G` already has a solution in `G`. -/
def IsExistentiallyClosed (G : Type u) [Group G] : Prop :=
  ∀ (n m : ℕ) (S : EqIneqSystem (Fin n) (Fin m)) (c : Fin m → G),
    S.IsConsistentOver c → ∃ v : Fin n → G, S.IsSolution v c

/-- Definitional unfolding of `Group.IsExistentiallyClosed`. -/
theorem isExistentiallyClosed_def (G : Type u) [Group G] : IsExistentiallyClosed G =
    ∀ (n m : ℕ) (S : EqIneqSystem (Fin n) (Fin m)) (c : Fin m → G),
      S.IsConsistentOver c → ∃ v : Fin n → G, S.IsSolution v c := by rfl

@[simp, grind =]
theorem isExistentiallyClosed_iff {G : Type u} [Group G] : IsExistentiallyClosed G ↔
    ∀ (n m : ℕ) (S : EqIneqSystem (Fin n) (Fin m)) (c : Fin m → G),
      S.IsConsistentOver c → ∃ v : Fin n → G, S.IsSolution v c := by rfl

/-- Every existentially closed group is nontrivial, witnessed by the single consistent inequation
`x ≠ 1` solved in `G × Multiplicative (ZMod 2)`. -/
theorem IsExistentiallyClosed.nontrivial {G : Type u} [Group G] (hEC : IsExistentiallyClosed G) :
    Nontrivial G := by
  let S : EqIneqSystem (Fin 1) (Fin 0) := ⟨[], [FreeGroup.of (Sum.inl 0)]⟩
  let Q : Type u := ULift.{u} (Multiplicative (ZMod 2))
  let H : Type u := G × Q
  have hcons : S.IsConsistentOver (Fin.elim0 : Fin 0 → G) := by
    refine ⟨H, inferInstance, MonoidHom.inl G Q, fun _ ↦ (1, ULift.up (Multiplicative.ofAdd 1)),
      Prod.mk_left_injective 1, EqIneqSystem.isSolution_of_forall _ _ _
        (fun _ hw ↦ by nomatch hw) fun w hw ↦ ?_⟩
    rw [List.mem_singleton.mp hw]
    simp only [EqIneqSystem.eval_of, Sum.elim_inl, ne_eq]
    intro h
    have hdown : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := congrArg (fun p : H ↦ p.2.down) h
    have hzero : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective (hdown.trans ofAdd_zero.symm)
    exact absurd hzero (by decide)
  obtain ⟨v, hv⟩ := hEC 1 0 S Fin.elim0 hcons
  exact ⟨⟨v 0, 1, (EqIneqSystem.isSolution_singleton_ineq_iff 0 v Fin.elim0).mp hv⟩⟩

/-- **Infinite order of `[b, t]` in `K ∗ ℤ`**: for any group `K` and nontrivial `b ≠ 1` in `K`, the
commutator `⁅inl b, inr (ofAdd 1)⁆` in `K ∗ Multiplicative ℤ` has infinite order (`orderOf = 0`). -/
theorem orderOf_commutator_inl_inr_ofAdd_one {K : Type*} [Group K] {b : K} (hb : b ≠ 1) :
    orderOf (⁅(inl b : Monoid.Coprod K (Multiplicative ℤ)),
      (inr (Multiplicative.ofAdd (1 : ℤ)) : Monoid.Coprod K (Multiplicative ℤ))⁆) = 0 := by
  classical
  let τ : Equiv.Perm (K × ℤ) :=
    { toFun := fun p ↦ if p.1 = 1 then (1, p.2 + 1) else p
      invFun := fun p ↦ if p.1 = 1 then (1, p.2 - 1) else p
      left_inv := fun ⟨x, n⟩ ↦ by by_cases hx : x = 1 <;> simp [hx]
      right_inv := fun ⟨x, n⟩ ↦ by by_cases hx : x = 1 <;> simp [hx] }
  let κ : K →* Equiv.Perm (K × ℤ) :=
    { toFun := fun k ↦
        { toFun := fun p ↦ (k * p.1, p.2)
          invFun := fun p ↦ (k⁻¹ * p.1, p.2)
          left_inv := fun ⟨x, n⟩ ↦ by simp
          right_inv := fun ⟨x, n⟩ ↦ by simp }
      map_one' := by ext ⟨x, n⟩ <;> simp
      map_mul' := fun k₁ k₂ ↦ by ext ⟨x, n⟩ <;> simp [mul_assoc] }
  let ρ : Monoid.Coprod K (Multiplicative ℤ) →* Equiv.Perm (K × ℤ) :=
    Monoid.Coprod.lift κ (zpowersHom (Equiv.Perm (K × ℤ)) τ)
  set c := ⁅(inl b : Monoid.Coprod K (Multiplicative ℤ)),
    (inr (Multiplicative.ofAdd (1 : ℤ)) : Monoid.Coprod K (Multiplicative ℤ))⁆
  have hact : ∀ n : ℤ, ρ c (1, n) = (1, n - 1) := fun n ↦ by
    have hbinv : b⁻¹ ≠ 1 := inv_ne_one.mpr hb
    have hstep : ρ c = ⁅κ b, τ⁆ := by simp [c, ρ, map_commutatorElement]
    rw [hstep, commutatorElement_def]; simp only [Equiv.Perm.mul_apply]
    have h1 : τ⁻¹ (1, n) = (1, n - 1) := by simp [τ]
    have h2 : (κ b)⁻¹ (1, n - 1) = (b⁻¹, n - 1) := by rw [← map_inv]; simp [κ]
    have h3 : τ (b⁻¹, n - 1) = (b⁻¹, n - 1) := by simp [τ, hbinv]
    rw [h1, h2, h3]; simp [κ]
  have hpow : ∀ m : ℕ, (ρ c ^ m) (1, 0) = (1, -(m : ℤ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hact]; push_cast; ring_nf
  rw [orderOf_eq_zero_iff']
  intro m hm hc
  have := congrArg (fun σ : Equiv.Perm (K × ℤ) ↦ (σ (1, 0)).2) (congrArg ρ hc)
  simp only [map_pow, hpow m, map_one, Equiv.Perm.one_apply] at this
  omega

private theorem exists_overgroup_commutator_conj {K : Type u} [Group K] (g₀ : K) {b : K}
    (hb : b ≠ 1) :
    ∃ (L : Type u) (_ : Group L) (j : K →* L) (t s u z : L),
      Function.Injective j ∧
      u * ⁅j b, t⁆ * u⁻¹ = j g₀ * s ∧
      z * ⁅j b, t⁆ * z⁻¹ = s := by
  let K₁ : Type u := GX K (ULift.{u} (Fin 2))
  let j₁ : K →* K₁ := inl
  let t₁ : K₁ := inr (FreeGroup.of (ULift.up 0))
  let s₁ : K₁ := inr (FreeGroup.of (ULift.up 1))
  have hord_c : orderOf ⁅j₁ b, t₁⁆ = 0 := by
    let f₁ : ULift.{u} (Fin 2) → Monoid.Coprod K (Multiplicative ℤ) :=
      fun i ↦ if i.down = 0 then inr (Multiplicative.ofAdd (1 : ℤ)) else 1
    let π₁ : K₁ →* Monoid.Coprod K (Multiplicative ℤ) :=
      TauCeti.GroupAlgGeom.eval (G := K) (X := ULift.{u} (Fin 2)) inl f₁
    have hπ₁ : π₁ ⁅j₁ b, t₁⁆ = ⁅(inl b : Monoid.Coprod K (Multiplicative ℤ)),
        (inr (Multiplicative.ofAdd (1 : ℤ)) : Monoid.Coprod K (Multiplicative ℤ))⁆ := by
      rw [map_commutatorElement]
      change ⁅TauCeti.GroupAlgGeom.eval (G := K) (X := ULift.{u} (Fin 2)) inl f₁ (inl b),
        TauCeti.GroupAlgGeom.eval (G := K) (X := ULift.{u} (Fin 2)) inl f₁
          (inr (FreeGroup.of (ULift.up 0)))⁆ = _
      rw [TauCeti.GroupAlgGeom.eval_inl, TauCeti.GroupAlgGeom.eval_inr_of]; simp [f₁]
    rw [orderOf_eq_zero_iff']; intro m hm hc
    have hpow : ⁅(inl b : Monoid.Coprod K (Multiplicative ℤ)),
        (inr (Multiplicative.ofAdd (1 : ℤ)) : Monoid.Coprod K (Multiplicative ℤ))⁆ ^ m = 1 := by
      rw [← hπ₁, ← map_pow, hc, map_one]
    exact (orderOf_eq_zero_iff'.mp (orderOf_commutator_inl_inr_ofAdd_one hb) m hm) hpow
  let f₂ : ULift.{u} (Fin 2) → Multiplicative ℤ :=
    fun i ↦ if i.down = 1 then Multiplicative.ofAdd (1 : ℤ) else 1
  let π₂ : K₁ →* Multiplicative ℤ :=
    TauCeti.GroupAlgGeom.eval (G := K) (X := ULift.{u} (Fin 2)) 1 f₂
  have hord_of_π₂ : ∀ x : K₁, π₂ x = Multiplicative.ofAdd (1 : ℤ) → orderOf x = 0 := by
    intro x hx; rw [orderOf_eq_zero_iff']; intro m hm hpow
    have h1 := congrArg π₂ hpow
    rw [map_pow, map_one, hx, ← ofAdd_nsmul, nsmul_one] at h1
    have hm0 : (m : ℤ) = 0 := Multiplicative.ofAdd.injective (h1.trans ofAdd_zero.symm)
    omega
  have hπ₂_s : π₂ s₁ = Multiplicative.ofAdd (1 : ℤ) := by
    change TauCeti.GroupAlgGeom.eval (G := K) (X := ULift.{u} (Fin 2)) 1 f₂
      (inr (FreeGroup.of (ULift.up 1))) = _
    rw [TauCeti.GroupAlgGeom.eval_inr_of]; simp [f₂]
  have hπ₂_gs : π₂ (j₁ g₀ * s₁) = Multiplicative.ofAdd (1 : ℤ) := by
    rw [map_mul, hπ₂_s]
    change TauCeti.GroupAlgGeom.eval (G := K) (X := ULift.{u} (Fin 2)) 1 f₂ (inl g₀) * _ = _
    rw [TauCeti.GroupAlgGeom.eval_inl]; simp
  obtain ⟨K₂, _, j₂, u₂, hj₂, hu₂⟩ := TauCeti.GroupAlgGeom.exists_overgroup_conj_eq_of_orderOf_eq
    ((hord_c).trans (hord_of_π₂ _ hπ₂_gs).symm)
  have hord2 : orderOf (j₂ ⁅j₁ b, t₁⁆) = orderOf (j₂ s₁) := by
    rw [orderOf_injective j₂ hj₂, orderOf_injective j₂ hj₂, hord_c, hord_of_π₂ _ hπ₂_s]
  obtain ⟨K₃, _, j₃, z₃, hj₃, hz₃⟩ :=
    TauCeti.GroupAlgGeom.exists_overgroup_conj_eq_of_orderOf_eq hord2
  refine ⟨K₃, inferInstance, (j₃.comp j₂).comp j₁, j₃ (j₂ t₁), j₃ (j₂ s₁), j₃ u₂, z₃,
    hj₃.comp (hj₂.comp inl_injective), ?_, ?_⟩
  · simpa [map_commutatorElement, mul_assoc] using congrArg j₃ hu₂
  · simpa [map_commutatorElement, mul_assoc] using hz₃

private theorem isAlgebraicallyClosed_elim_gx {G : Type u} [Group G]
    (hAC : IsAlgebraicallyClosed G) :
    ∀ (k : ℕ) {n : ℕ} (eqs ineqs : List (GX G (ULift.{u} (Fin n)))),
      ineqs.length = k →
      (∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : ULift.{u} (Fin n) → H),
        Function.Injective ι ∧
        (∀ e ∈ eqs, TauCeti.GroupAlgGeom.eval ι v e = 1) ∧
        (∀ w ∈ ineqs, TauCeti.GroupAlgGeom.eval ι v w ≠ 1)) →
      ∃ v : ULift.{u} (Fin n) → G,
        (∀ e ∈ eqs, TauCeti.GroupAlgGeom.eval (.id G) v e = 1) ∧
        (∀ w ∈ ineqs, TauCeti.GroupAlgGeom.eval (.id G) v w ≠ 1)
  | 0, n, eqs, ineqs, hlen, ⟨H, instH, ι, v, hι, heqs, _⟩ => by
    have hineqs : ineqs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hineqs
    obtain ⟨v₀, hv₀⟩ := hAC.2 n {e | e ∈ eqs} eqs.finite_toSet
      (isSolvableInOvergroup_iff.mpr ⟨H, instH, ι, v, hι, mem_V.mpr fun e he ↦ heqs e he⟩)
    exact ⟨v₀, fun e he ↦ mem_V.mp hv₀ e he, fun _ hw ↦ by nomatch hw⟩
  | k + 1, n, eqs, ineqs, hlen, ⟨H, _, ι, v, hι, heqs, hineqs⟩ => by
    rcases ineqs with _ | ⟨w₀, ineqs⟩
    · simp at hlen
    have hlen' : ineqs.length = k := Nat.succ.inj hlen
    have : Nontrivial G := hAC.1
    obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
    let sh : ULift.{u} (Fin n) → ULift.{u} (Fin (n + 4)) := fun i ↦ ULift.up (Fin.castAdd 4 i.down)
    let embed : GX G (ULift.{u} (Fin n)) →* GX G (ULift.{u} (Fin (n + 4))) :=
      Monoid.Coprod.map (.id G) (FreeGroup.map sh)
    let x_t : GX G (ULift.{u} (Fin (n + 4))) := inr (FreeGroup.of (ULift.up (Fin.natAdd n 0)))
    let x_s : GX G (ULift.{u} (Fin (n + 4))) := inr (FreeGroup.of (ULift.up (Fin.natAdd n 1)))
    let x_u : GX G (ULift.{u} (Fin (n + 4))) := inr (FreeGroup.of (ULift.up (Fin.natAdd n 2)))
    let x_z : GX G (ULift.{u} (Fin (n + 4))) := inr (FreeGroup.of (ULift.up (Fin.natAdd n 3)))
    let e₁ : GX G (ULift.{u} (Fin (n + 4))) := x_u * ⁅embed w₀, x_t⁆ * x_u⁻¹ * (inl g₀ * x_s)⁻¹
    let e₂ : GX G (ULift.{u} (Fin (n + 4))) := x_z * ⁅embed w₀, x_t⁆ * x_z⁻¹ * x_s⁻¹
    let eqs' : List (GX G (ULift.{u} (Fin (n + 4)))) := e₁ :: e₂ :: eqs.map embed
    let ineqs' : List (GX G (ULift.{u} (Fin (n + 4)))) := ineqs.map embed
    obtain ⟨L, instL, j, tL, sL, uL, zL, hj, heq1, heq2⟩ :=
      exists_overgroup_commutator_conj (ι g₀) (hineqs w₀ List.mem_cons_self)
    let tailL : Fin 4 → L := fun i ↦ match i with | 0 => tL | 1 => sL | 2 => uL | 3 => zL
    let v' : ULift.{u} (Fin (n + 4)) → L :=
      fun i ↦ Fin.append (fun a : Fin n ↦ j (v (ULift.up a))) tailL i.down
    have hv'_sh : v' ∘ sh = j ∘ v := funext fun i ↦ by simp [v', sh, Fin.append_left]
    have hv'_nat : ∀ c : Fin 4, v' (ULift.up (Fin.natAdd n c)) = tailL c := fun c ↦ by
      simp [v', Fin.append_right]
    have hj_eval : ∀ w : GX G (ULift.{u} (Fin n)),
        TauCeti.GroupAlgGeom.eval (j.comp ι) (j ∘ v) w = j (TauCeti.GroupAlgGeom.eval ι v w) :=
      fun w ↦ (DFunLike.congr_fun (MonoidHom.comp_eval j) w).symm
    have hcons' : ∃ (H' : Type u) (_ : Group H') (ι' : G →* H')
        (u' : ULift.{u} (Fin (n + 4)) → H'), Function.Injective ι' ∧
        (∀ e ∈ eqs', TauCeti.GroupAlgGeom.eval ι' u' e = 1) ∧
        (∀ w ∈ ineqs', TauCeti.GroupAlgGeom.eval ι' u' w ≠ 1) := by
      refine ⟨L, instL, j.comp ι, v', hj.comp hι, fun e he ↦ ?_, fun u hu ↦ ?_⟩
      · simp only [eqs', List.mem_cons, List.mem_map] at he
        rcases he with rfl | rfl | ⟨w, hw, rfl⟩
        · simp only [e₁, x_t, x_s, x_u, map_mul, map_inv, map_commutatorElement, embed,
            TauCeti.GroupAlgGeom.eval_map, MonoidHom.comp_id, hv'_sh, hj_eval,
            TauCeti.GroupAlgGeom.eval_inl, TauCeti.GroupAlgGeom.eval_inr_of, MonoidHom.comp_apply,
            hv'_nat, tailL, mul_inv_eq_one, heq1]
        · simp only [e₂, x_t, x_s, x_z, map_mul, map_inv, map_commutatorElement, embed,
            TauCeti.GroupAlgGeom.eval_map, MonoidHom.comp_id, hv'_sh, hj_eval,
            TauCeti.GroupAlgGeom.eval_inr_of, hv'_nat, tailL, mul_inv_eq_one, heq2]
        · simp only [embed, TauCeti.GroupAlgGeom.eval_map, MonoidHom.comp_id, hv'_sh, hj_eval,
            heqs w hw, map_one]
      · simp only [ineqs', List.mem_map] at hu
        obtain ⟨w, hw, rfl⟩ := hu
        simp only [embed, TauCeti.GroupAlgGeom.eval_map, MonoidHom.comp_id, hv'_sh, hj_eval, ne_eq,
          map_eq_one_iff j hj]
        exact hineqs w (List.mem_cons_of_mem w₀ hw)
    obtain ⟨v₀, hv₀_eq, hv₀_ineq⟩ := isAlgebraicallyClosed_elim_gx hAC k eqs' ineqs'
      (by simp [ineqs', hlen']) hcons'
    refine ⟨v₀ ∘ sh, fun e he ↦ ?_, fun w hw ↦ ?_⟩
    · simpa [embed, TauCeti.GroupAlgGeom.eval_map] using
        hv₀_eq (embed e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he)))
    · rcases List.mem_cons.mp hw with rfl | hw
      · intro hw₀_zero
        have he1 := hv₀_eq e₁ List.mem_cons_self
        have he2 := hv₀_eq e₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [e₁, map_mul, map_inv, map_commutatorElement, embed,
          TauCeti.GroupAlgGeom.eval_map, MonoidHom.comp_id, hw₀_zero, commutatorElement_one_left,
          mul_one, mul_inv_cancel, one_mul, inv_eq_one, TauCeti.GroupAlgGeom.eval_inl,
          MonoidHom.id_apply] at he1
        simp only [e₂, map_mul, map_inv, map_commutatorElement, embed,
          TauCeti.GroupAlgGeom.eval_map, MonoidHom.comp_id, hw₀_zero, commutatorElement_one_left,
          mul_one, mul_inv_cancel, one_mul, inv_eq_one] at he2
        rw [he2, mul_one] at he1; exact hg₀ he1
      · simpa [embed, TauCeti.GroupAlgGeom.eval_map] using
          hv₀_ineq (embed w) (List.mem_map_of_mem hw)

/-- If `G` is algebraically closed, every consistent finite equation-inequation system over an
arbitrary finite variable alphabet `Y` and parameter alphabet `A` has a solution in `G`. -/
theorem IsAlgebraicallyClosed.exists_isSolution {G : Type u} [Group G]
    (hAC : IsAlgebraicallyClosed G) {Y A : Type*} [Finite Y] (S : EqIneqSystem Y A) (c : A → G)
    (hcons : S.IsConsistentOver c) : ∃ v : Y → G, S.IsSolution v c := by
  obtain ⟨n, ⟨eY⟩⟩ := Finite.exists_equiv_fin Y
  let Z : Type u := ULift.{u} (Fin n)
  let fY : Y ≃ Z := eY.trans Equiv.ulift.symm
  let tr : FreeGroup (Y ⊕ A) →* GX G Z :=
    FreeGroup.lift (Sum.elim (fun y ↦ inr (FreeGroup.of (fY y))) (fun a ↦ inl (c a)))
  have htr_eval : ∀ {H : Type u} [Group H] (ι : G →* H) (vZ : Z → H) (w : FreeGroup (Y ⊕ A)),
      TauCeti.GroupAlgGeom.eval ι vZ (tr w) = EqIneqSystem.eval (vZ ∘ fY) (ι ∘ c) w := by
    intro H _ ι vZ w; rw [← MonoidHom.comp_apply]; congr 1; apply FreeGroup.ext_hom
    rintro (y | a)
    · simp only [tr, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inl,
        EqIneqSystem.eval_of, Function.comp_apply]
      exact TauCeti.GroupAlgGeom.eval_inr_of ι vZ (fY y)
    · simp only [tr, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inr,
        EqIneqSystem.eval_of, Function.comp_apply]
      exact TauCeti.GroupAlgGeom.eval_inl ι vZ (c a)
  obtain ⟨H, instH, ι, v, hι, hsol⟩ := hcons
  obtain ⟨hsol_eqs, hsol_ineqs⟩ := (EqIneqSystem.isSolution_iff _ _ _).mp hsol
  have hvf : (v ∘ fY.symm) ∘ fY = v := funext fun y ↦ by simp
  have hgx_cons : ∃ (H' : Type u) (_ : Group H') (ι' : G →* H') (v' : Z → H'),
      Function.Injective ι' ∧
      (∀ e ∈ S.eqs.map tr, TauCeti.GroupAlgGeom.eval ι' v' e = 1) ∧
      (∀ w ∈ S.ineqs.map tr, TauCeti.GroupAlgGeom.eval ι' v' w ≠ 1) := by
    refine ⟨H, instH, ι, v ∘ fY.symm, hι, ?_, ?_⟩ <;> simp only [List.mem_map] <;>
      rintro _ ⟨w, hw, rfl⟩ <;> rw [htr_eval, hvf]
    · exact hsol_eqs w hw
    · exact hsol_ineqs w hw
  obtain ⟨vZ, heq, hineq⟩ := isAlgebraicallyClosed_elim_gx hAC S.ineqs.length
    (S.eqs.map tr) (S.ineqs.map tr) (by simp) hgx_cons
  refine ⟨vZ ∘ fY, EqIneqSystem.isSolution_of_forall _ _ _ ?_ ?_⟩
  · intro w hw; simpa [htr_eval] using heq (tr w) (List.mem_map_of_mem hw)
  · intro w hw; simpa [htr_eval] using hineq (tr w) (List.mem_map_of_mem hw)

private theorem exists_fin_factor_gx_word {G : Type u} [Group G] {n : ℕ}
    (w : GX G (ULift.{u} (Fin n))) :
    ∃ (m : ℕ) (c : Fin m → G) (u : FreeGroup (Fin n ⊕ Fin m)),
      ∀ {H : Type u} [Group H] (ι : G →* H) (v : Fin n → H),
        EqIneqSystem.eval v (ι ∘ c) u =
          TauCeti.GroupAlgGeom.eval ι (fun x ↦ v x.down) w := by
  induction w using Monoid.Coprod.induction_on with
  | inl g => exact ⟨1, fun _ ↦ g, FreeGroup.of (Sum.inr 0), fun _ _ ↦ by simp⟩
  | inr xw =>
    refine ⟨0, Fin.elim0, FreeGroup.map (fun x ↦ Sum.inl x.down) xw, fun ι v ↦ ?_⟩
    rw [TauCeti.GroupAlgGeom.eval_inr, ← MonoidHom.comp_apply]; congr 1
    exact FreeGroup.ext_hom _ _ fun x ↦ by simp
  | mul w₁ w₂ ih₁ ih₂ =>
    obtain ⟨m₁, c₁, u₁, hu₁⟩ := ih₁
    obtain ⟨m₂, c₂, u₂, hu₂⟩ := ih₂
    let c : Fin (m₁ + m₂) → G := Fin.append c₁ c₂
    refine ⟨m₁ + m₂, c,
      FreeGroup.map (Sum.map id (Fin.castAdd m₂)) u₁ *
        FreeGroup.map (Sum.map id (Fin.natAdd m₁)) u₂, fun ι v ↦ ?_⟩
    rw [map_mul, map_mul, ← hu₁ ι v, ← hu₂ ι v]; congr 1 <;> rw [← MonoidHom.comp_apply] <;>
      congr 1
    · exact FreeGroup.ext_hom _ _ (by rintro (i | j) <;> simp [c, Fin.append_left])
    · exact FreeGroup.ext_hom _ _ (by rintro (i | j) <;> simp [c, Fin.append_right])

private theorem exists_fin_factor_gx_list {G : Type u} [Group G] {n : ℕ} :
    ∀ (L : List (GX G (ULift.{u} (Fin n)))),
      ∃ (m : ℕ) (c : Fin m → G) (eqs : List (FreeGroup (Fin n ⊕ Fin m))),
        ∀ {H : Type u} [Group H] (ι : G →* H) (v : Fin n → H),
          (∀ u ∈ eqs, EqIneqSystem.eval v (ι ∘ c) u = 1) ↔
            (∀ w ∈ L, TauCeti.GroupAlgGeom.eval ι (fun x ↦ v x.down) w = 1)
  | [] => ⟨0, Fin.elim0, [], fun _ _ ↦ by simp⟩
  | w :: L => by
    obtain ⟨m₁, c₁, u, hu⟩ := exists_fin_factor_gx_word w
    obtain ⟨m₂, c₂, eqs, heqs⟩ := exists_fin_factor_gx_list L
    let c : Fin (m₁ + m₂) → G := Fin.append c₁ c₂
    let u' : FreeGroup (Fin n ⊕ Fin (m₁ + m₂)) := FreeGroup.map (Sum.map id (Fin.castAdd m₂)) u
    let eqs' : List (FreeGroup (Fin n ⊕ Fin (m₁ + m₂))) :=
      eqs.map (FreeGroup.map (Sum.map id (Fin.natAdd m₁)))
    refine ⟨m₁ + m₂, c, u' :: eqs', fun ι v ↦ ?_⟩
    have hu' : EqIneqSystem.eval v (ι ∘ c) u' = EqIneqSystem.eval v (ι ∘ c₁) u := by
      rw [← MonoidHom.comp_apply]; congr 1
      exact FreeGroup.ext_hom _ _ (by rintro (i | j) <;> simp [c, Fin.append_left])
    have heqs' : ∀ z : FreeGroup (Fin n ⊕ Fin m₂),
        EqIneqSystem.eval v (ι ∘ c) (FreeGroup.map (Sum.map id (Fin.natAdd m₁)) z) =
          EqIneqSystem.eval v (ι ∘ c₂) z := fun z ↦ by
      rw [← MonoidHom.comp_apply]; congr 1
      exact FreeGroup.ext_hom _ _ (by rintro (i | j) <;> simp [c, Fin.append_right])
    simp only [List.mem_cons, forall_eq_or_imp, eqs', List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, hu', hu ι v, heqs', heqs ι v]

/-- **B. H. Neumann's theorem (1952)**: a group `G` is existentially closed if and only if `G` is
algebraically closed. -/
theorem isExistentiallyClosed_iff_isAlgebraicallyClosed {G : Type u} [Group G] :
    IsExistentiallyClosed G ↔ IsAlgebraicallyClosed G := by
  refine ⟨fun hEC ↦ ⟨hEC.nontrivial, fun n S hSfin hSsolv ↦ ?_⟩,
    fun hAC _ _ S c hcons ↦ hAC.exists_isSolution S c hcons⟩
  obtain ⟨L_gx, hL_gx⟩ := hSfin.exists_finset_coe
  obtain ⟨m, c, eqs, heqs⟩ := exists_fin_factor_gx_list L_gx.toList
  let sys : EqIneqSystem (Fin n) (Fin m) := ⟨eqs, []⟩
  have hcons : sys.IsConsistentOver c := by
    obtain ⟨H, instH, ι, v, hι, hv⟩ := isSolvableInOvergroup_iff.mp hSsolv
    refine ⟨H, instH, ι, fun i ↦ v (ULift.up i), hι,
      EqIneqSystem.isSolution_of_forall _ _ _ ?_ fun _ h ↦ by nomatch h⟩
    exact (heqs ι (fun i ↦ v (ULift.up i))).mpr fun w hw ↦
      mem_V.mp hv w (hL_gx ▸ Finset.mem_toList.mp hw)
  obtain ⟨v₀, hv₀⟩ := hEC n m sys c hcons
  have hv₀_L := (heqs (.id G) v₀).mp ((EqIneqSystem.isSolution_iff _ _ _).mp hv₀).1
  exact ⟨fun x ↦ v₀ x.down, mem_V.mpr fun w hw ↦
    hv₀_L w (Finset.mem_toList.mpr (Finset.mem_coe.mp (hL_gx.symm ▸ hw)))⟩

/-- Equivalence of `Group.IsExistentiallyClosed` with consistency reflection over arbitrary finite
variable alphabets `Y : Type v` and parameter alphabets `A : Type v`. -/
theorem isExistentiallyClosed_iff_forall_finite {G : Type u} [Group G] :
    IsExistentiallyClosed G ↔
      ∀ (Y A : Type v) [Finite Y] (S : EqIneqSystem Y A) (c : A → G),
        S.IsConsistentOver c → ∃ v : Y → G, S.IsSolution v c := by
  refine ⟨fun hEC Y A _ S c hcons ↦
    (isExistentiallyClosed_iff_isAlgebraicallyClosed.mp hEC).exists_isSolution S c hcons,
    fun h n m S c hcons ↦ ?_⟩
  let Y : Type v := ULift.{v} (Fin n)
  let A : Type v := ULift.{v} (Fin m)
  let S' : EqIneqSystem Y A :=
    ⟨S.eqs.map (FreeGroup.map (Sum.map ULift.up ULift.up)),
     S.ineqs.map (FreeGroup.map (Sum.map ULift.up ULift.up))⟩
  let c' : A → G := fun a ↦ c a.down
  have htr : ∀ {H : Type u} [Group H] (u : Y → H) (d : Fin m → H) (w : FreeGroup (Fin n ⊕ Fin m)),
      EqIneqSystem.eval u (fun a : A ↦ d a.down)
        (FreeGroup.map (Sum.map ULift.up ULift.up) w) =
      EqIneqSystem.eval (fun i ↦ u (ULift.up i)) d w := by
    intro H _ u d w; rw [← MonoidHom.comp_apply]; congr 1
    exact FreeGroup.ext_hom _ _ (by rintro (i | j) <;> simp)
  have hcons' : S'.IsConsistentOver c' := by
    obtain ⟨H, instH, ι, u, hι, hsol⟩ := hcons
    obtain ⟨heq, hineq⟩ := (EqIneqSystem.isSolution_iff _ _ _).mp hsol
    have hc_eq : ι ∘ c' = fun a : A ↦ (ι ∘ c) a.down := rfl
    refine ⟨H, instH, ι, fun y ↦ u y.down, hι, EqIneqSystem.isSolution_of_forall _ _ _ ?_ ?_⟩ <;>
      simp only [S', List.mem_map] <;> rintro _ ⟨w, hw, rfl⟩ <;>
      rw [hc_eq, htr (fun y : Y ↦ u y.down) (ι ∘ c) w]
    · exact heq w hw
    · exact hineq w hw
  obtain ⟨v', hv'⟩ := h Y A S' c' hcons'
  obtain ⟨heq', hineq'⟩ := (EqIneqSystem.isSolution_iff _ _ _).mp hv'
  refine ⟨fun i ↦ v' (ULift.up i), EqIneqSystem.isSolution_of_forall _ _ _ ?_ ?_⟩
  · intro w hw; exact (htr v' c w).symm.trans (heq' _ (List.mem_map_of_mem hw))
  · intro w hw; rw [← htr v' c w]; exact hineq' _ (List.mem_map_of_mem hw)

/-! ### 2. Structural Properties and Non-Examples of Algebraically Closed Groups -/

/-- **Divisibility (root extraction)**: every algebraically closed group `G` contains `d`-th roots
for all `1 ≤ d` and all `g ∈ G`. -/
theorem IsAlgebraicallyClosed.exists_pow_eq {G : Type u} [Group G]
    (hG : IsAlgebraicallyClosed G) {d : ℕ} (hd : 1 ≤ d) (g : G) :
    ∃ x : G, x ^ d = g := by
  obtain ⟨v, hv⟩ := hG.nonempty_V (Set.finite_singleton _) (isSolvableInOvergroup_root hd g)
  exact ⟨v PUnit.unit, by simpa [mul_inv_eq_one] using mem_V.mp hv _ rfl⟩

/-- **Conjugacy by element order**: in an algebraically closed group `G`, two elements `g₁, g₂ : G`
are conjugate if and only if `orderOf g₁ = orderOf g₂`. -/
theorem IsAlgebraicallyClosed.isConj_iff_orderOf_eq {G : Type u} [Group G]
    (hG : IsAlgebraicallyClosed G) {g₁ g₂ : G} : IsConj g₁ g₂ ↔ orderOf g₁ = orderOf g₂ := by
  refine ⟨fun hconj ↦ ?_, fun hord ↦ ?_⟩
  · obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    exact SemiconjBy.orderOf_eq c (by rw [SemiconjBy, ← hc]; group)
  · obtain ⟨v, hv⟩ := hG.nonempty_V (Set.finite_singleton _)
      (isSolvableInOvergroup_conjEquationWord_iff.mpr hord)
    exact isConj_iff.mpr ⟨v PUnit.unit, by simpa using mem_V_singleton_conjEquationWord_iff.mp hv⟩

/-- **Realization of every finite element order**: for every `1 ≤ m`, an algebraically closed group
`G` contains an element of exact order `m`. -/
theorem IsAlgebraicallyClosed.exists_orderOf_eq {G : Type u} [Group G]
    (hG : IsAlgebraicallyClosed G) {m : ℕ} (hm : 1 ≤ m) :
    ∃ x : G, orderOf x = m := by
  have : NeZero m := ⟨by omega⟩
  let xVar : FreeGroup (Fin 1 ⊕ Fin 0) := FreeGroup.of (Sum.inl 0)
  let ineqs : List (FreeGroup (Fin 1 ⊕ Fin 0)) :=
    (List.range m).filterMap fun d ↦ if 1 ≤ d then some (xVar ^ d) else none
  let sys : EqIneqSystem (Fin 1) (Fin 0) := ⟨[xVar ^ m], ineqs⟩
  let Q : Type u := ULift.{u} (Multiplicative (ZMod m))
  let H : Type u := G × Q
  let gen : Q := ULift.up (Multiplicative.ofAdd 1)
  let πH : H →* Multiplicative (ZMod m) :=
    MulEquiv.ulift.toMonoidHom.comp (MonoidHom.snd G Q)
  have hπH_gen : πH (1, gen) = Multiplicative.ofAdd (1 : ZMod m) := rfl
  have hord_base : orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hcons : sys.IsConsistentOver (Fin.elim0 : Fin 0 → G) := by
    refine ⟨H, inferInstance, MonoidHom.inl G Q, fun _ ↦ (1, gen), Prod.mk_left_injective 1,
      EqIneqSystem.isSolution_of_forall _ _ _ ?_ ?_⟩
    · simp only [sys, List.mem_singleton, forall_eq, map_pow, xVar, EqIneqSystem.eval_of,
        Sum.elim_inl]
      have hbase_m : (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
        rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
      have hfst : (((1, gen) : H) ^ m).1 = 1 := by
        change MonoidHom.fst G Q (((1, gen) : H) ^ m) = 1; rw [map_pow]; simp
      have hsnd : (((1, gen) : H) ^ m).2 = 1 := by
        apply MulEquiv.ulift.injective; change πH (((1, gen) : H) ^ m) = 1
        rw [map_pow, hπH_gen, hbase_m]
      exact Prod.ext hfst hsnd
    · intro w hw
      simp only [sys, ineqs, List.mem_filterMap, List.mem_range] at hw
      obtain ⟨d, hd_lt, hd_some⟩ := hw
      split_ifs at hd_some with hd1
      cases hd_some
      simp only [map_pow, xVar, EqIneqSystem.eval_of, Sum.elim_inl, ne_eq]
      intro hpow
      have hpow2 : (Multiplicative.ofAdd (1 : ZMod m)) ^ d = 1 := by
        have h1 := congrArg πH hpow; rwa [map_pow, map_one, hπH_gen] at h1
      have hle : m ≤ d := Nat.le_of_dvd (by omega) (hord_base ▸ orderOf_dvd_of_pow_eq_one hpow2)
      omega
  obtain ⟨v, hv⟩ := (isExistentiallyClosed_iff_isAlgebraicallyClosed.mpr hG) 1 0 sys Fin.elim0 hcons
  obtain ⟨heq, hineq⟩ := (EqIneqSystem.isSolution_iff _ _ _).mp hv
  refine ⟨v 0, (orderOf_eq_iff (by omega)).mpr ⟨?_, fun d hd_lt hd_pos ↦ ?_⟩⟩
  · simpa [sys, xVar] using heq (xVar ^ m) List.mem_cons_self
  · have hmem : xVar ^ d ∈ ineqs := List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt,
      by have hd1 : 1 ≤ d := hd_pos; simp [hd1]⟩
    simpa [xVar] using hineq (xVar ^ d) hmem

/-- Every algebraically closed group is infinite. -/
theorem IsAlgebraicallyClosed.infinite {G : Type u} [Group G] (hG : IsAlgebraicallyClosed G) :
    Infinite G := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  obtain ⟨x, hx⟩ := hG.exists_orderOf_eq (m := Nat.card G + 1) (by omega)
  have hle := Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard x); omega

/-- **Simplicity**: every algebraically closed group is a simple group (`IsSimpleGroup G`). -/
theorem IsAlgebraicallyClosed.isSimpleGroup {G : Type u} [Group G]
    (hG : IsAlgebraicallyClosed G) : IsSimpleGroup G := by
  have : Nontrivial G := hG.1
  refine ⟨fun N hN ↦ ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun g _ ↦ ?_)
    by_cases hg1 : g = 1
    · exact hg1 ▸ N.one_mem
    · obtain ⟨x₀, hx₀N, hx₀1⟩ : ∃ x₀ ∈ N, x₀ ≠ 1 := by
        by_contra hall; push Not at hall; exact hbot (eq_bot_iff.mpr fun x hx ↦ hall x hx)
      obtain ⟨L, instL, j, tL, sL, uL, zL, hj, heq1, heq2⟩ :=
        exists_overgroup_commutator_conj g hx₀1
      let X₄ := ULift.{u} (Fin 4)
      let x_t : GX G X₄ := inr (FreeGroup.of (ULift.up 0))
      let x_s : GX G X₄ := inr (FreeGroup.of (ULift.up 1))
      let x_u : GX G X₄ := inr (FreeGroup.of (ULift.up 2))
      let x_z : GX G X₄ := inr (FreeGroup.of (ULift.up 3))
      let e₁ : GX G X₄ := x_u * ⁅(inl x₀ : GX G X₄), x_t⁆ * x_u⁻¹ * ((inl g : GX G X₄) * x_s)⁻¹
      let e₂ : GX G X₄ := x_z * ⁅(inl x₀ : GX G X₄), x_t⁆ * x_z⁻¹ * x_s⁻¹
      have hsolv : IsSolvableInOvergroup ({e₁, e₂} : Set (GX G X₄)) := by
        let vL : X₄ → L := fun i ↦ match i.down with | 0 => tL | 1 => sL | 2 => uL | 3 => zL
        refine isSolvableInOvergroup_iff.mpr ⟨L, instL, j, vL, hj, mem_V.mpr fun w hw ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · simp [e₁, x_t, x_s, x_u, vL, map_commutatorElement, heq1]
        · rw [Set.mem_singleton_iff.mp hw]
          simp [e₂, x_t, x_s, x_z, vL, map_commutatorElement, heq2]
      obtain ⟨v, hv⟩ := hG.2 4 {e₁, e₂} ((Set.finite_singleton e₂).insert e₁) hsolv
      have hv1 := mem_V.mp hv e₁ (Set.mem_insert _ _)
      have hv2 := mem_V.mp hv e₂ (Set.mem_insert_of_mem _ rfl)
      simp only [e₁, x_t, x_s, x_u, map_mul, map_inv, map_commutatorElement, eval_inl,
        eval_inr_of, MonoidHom.id_apply, mul_inv_eq_one] at hv1
      simp only [e₂, x_t, x_s, x_z, map_mul, map_inv, map_commutatorElement, eval_inl,
        eval_inr_of, MonoidHom.id_apply, mul_inv_eq_one] at hv2
      have hcomm_mem : ⁅x₀, v (ULift.up 0)⁆ ∈ N := by
        have hrel : ⁅x₀, v (ULift.up 0)⁆ = x₀ * (v (ULift.up 0) * x₀⁻¹ * (v (ULift.up 0))⁻¹) := by
          group
        rw [hrel]
        exact N.mul_mem hx₀N (hN.conj_mem x₀⁻¹ (N.inv_mem hx₀N) (v (ULift.up 0)))
      have hs_mem : v (ULift.up 1) ∈ N := hv2 ▸ hN.conj_mem _ hcomm_mem (v (ULift.up 3))
      have hgs_mem : g * v (ULift.up 1) ∈ N := hv1 ▸ hN.conj_mem _ hcomm_mem (v (ULift.up 2))
      simpa using N.mul_mem hgs_mem (N.inv_mem hs_mem)

/-- **Noncommutativity**: every algebraically closed group contains two noncommuting elements. -/
theorem IsAlgebraicallyClosed.exists_not_commute {G : Type u} [Group G]
    (hG : IsAlgebraicallyClosed G) : ∃ x y : G, ¬ Commute x y := by
  by_contra hcomm; push Not at hcomm
  let instComm : CommGroup G := { ‹Group G› with mul_comm := fun a b ↦ (hcomm a b).eq }
  have hprime : (Nat.card G).Prime := @IsSimpleGroup.prime_card G instComm hG.isSimpleGroup
  have : Infinite G := hG.infinite
  exact Nat.not_prime_zero (@Nat.card_eq_zero_of_infinite G hG.infinite ▸ hprime)

/-- **Trivial center**: every algebraically closed group has trivial center
`Subgroup.center G = ⊥`. -/
theorem IsAlgebraicallyClosed.center_eq_bot {G : Type u} [Group G]
    (hG : IsAlgebraicallyClosed G) : Subgroup.center G = ⊥ := by
  rcases hG.isSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with hbot | htop
  · exact hbot
  · obtain ⟨x, y, hxy⟩ := hG.exists_not_commute
    have hx : x ∈ Subgroup.center G := htop ▸ Subgroup.mem_top x
    exact (hxy ((commute_iff_eq x y).mpr (Subgroup.mem_center_iff.mp hx y).symm)).elim

/-- No torsion-free group is algebraically closed (since it lacks elements of order `2`). -/
theorem not_isAlgebraicallyClosed_of_isMulTorsionFree (G : Type u) [Group G] [IsMulTorsionFree G] :
    ¬ IsAlgebraicallyClosed G := fun hG ↦ by
  obtain ⟨x, hx⟩ := hG.exists_orderOf_eq (m := 2) (by decide)
  have hpow : x ^ (2 : ℤ) = 1 := zpow_natCast x 2 ▸ hx ▸ pow_orderOf_eq_one x
  rw [(IsMulTorsionFree.zpow_eq_one_iff_left (by decide)).mp hpow, orderOf_one] at hx; omega

/-- **Non-example (`(ℚ, +)`)**: the divisible abelian group `Multiplicative ℚ` is nontrivial,
divisible, and infinite, yet is not algebraically closed. -/
theorem not_isAlgebraicallyClosed_multiplicative_rat :
    ¬ IsAlgebraicallyClosed (Multiplicative ℚ) := fun hQ ↦
  let ⟨x, y, hxy⟩ := hQ.exists_not_commute; hxy (Commute.all x y)

/-- **Non-example (finite groups)**: no finite group is algebraically closed. -/
theorem not_isAlgebraicallyClosed_of_finite (G : Type u) [Group G] [Finite G] :
    ¬ IsAlgebraicallyClosed G := fun hG ↦ @not_finite G hG.infinite ‹Finite G›

/-- **Non-example (`S₃`)**: the nonabelian symmetric group `Equiv.Perm (Fin 3)` has trivial center,
yet is not algebraically closed. -/
theorem not_isAlgebraicallyClosed_perm_fin_three :
    ¬ IsAlgebraicallyClosed (Equiv.Perm (Fin 3)) :=
  not_isAlgebraicallyClosed_of_finite (Equiv.Perm (Fin 3))

/-- **Non-example (free groups)**: no free group `FreeGroup α` is algebraically closed. -/
theorem not_isAlgebraicallyClosed_freeGroup (α : Type u) :
    ¬ IsAlgebraicallyClosed (FreeGroup α) :=
  not_isAlgebraicallyClosed_of_isMulTorsionFree (FreeGroup α)

/-- **Non-example (`(ℚ, +)` for `IsExistentiallyClosed`)**: the nontrivial divisible abelian group
`Multiplicative ℚ` is not existentially closed. -/
theorem not_isExistentiallyClosed_multiplicative_rat :
    ¬ IsExistentiallyClosed (Multiplicative ℚ) :=
  mt isExistentiallyClosed_iff_isAlgebraicallyClosed.mp not_isAlgebraicallyClosed_multiplicative_rat

/-! ### 3. Scott's Embedding Theorem and Existence of Algebraically Closed Groups -/

section ScottTheorem

private def ConsistentSysIdx (G : Type u) [Group G] : Type u :=
  { p : Σ (n m : ℕ), EqIneqSystem (Fin n) (Fin m) × (Fin m → G) //
    p.2.2.1.IsConsistentOver p.2.2.2 }

private noncomputable def consistentWitnessGroup {G : Type u} [Group G]
    (i : ConsistentSysIdx G) : Type u := Classical.choose i.2

private noncomputable instance instGroupConsistentWitnessGroup {G : Type u} [Group G]
    (i : ConsistentSysIdx G) : Group (consistentWitnessGroup i) := i.2.choose_spec.choose

private noncomputable def consistentWitnessHom {G : Type u} [Group G]
    (i : ConsistentSysIdx G) : G →* consistentWitnessGroup i := i.2.choose_spec.choose_spec.choose

private noncomputable def consistentWitnessSol {G : Type u} [Group G]
    (i : ConsistentSysIdx G) : Fin i.1.1 → consistentWitnessGroup i :=
  i.2.choose_spec.choose_spec.choose_spec.choose

private theorem consistentWitness_spec {G : Type u} [Group G] (i : ConsistentSysIdx G) :
    Function.Injective (consistentWitnessHom i) ∧
      i.1.2.2.1.IsSolution (consistentWitnessSol i) (consistentWitnessHom i ∘ i.1.2.2.2) :=
  i.2.choose_spec.choose_spec.choose_spec.choose_spec

private def ecStep (G : Type u) [Group G] : Type u :=
  Monoid.PushoutI (consistentWitnessHom (G := G))

private noncomputable instance instGroupEcStep (G : Type u) [Group G] : Group (ecStep G) :=
  inferInstanceAs (Group (Monoid.PushoutI (consistentWitnessHom (G := G))))

private noncomputable def ecStepHom (G : Type u) [Group G] : G →* ecStep G :=
  Monoid.PushoutI.base (consistentWitnessHom (G := G))

private theorem ecStepHom_injective (G : Type u) [Group G] :
    Function.Injective (ecStepHom G) :=
  Monoid.PushoutI.base_injective fun i ↦ (consistentWitness_spec i).1

private theorem ecStep_solves {G : Type u} [Group G] {n m : ℕ}
    (S : EqIneqSystem (Fin n) (Fin m)) (c : Fin m → G) (hcons : S.IsConsistentOver c) :
    ∃ v : Fin n → ecStep G, S.IsSolution v (ecStepHom G ∘ c) := by
  let idx : ConsistentSysIdx G := ⟨⟨n, m, S, c⟩, hcons⟩
  let η : consistentWitnessGroup idx →* ecStep G :=
    Monoid.PushoutI.of (φ := consistentWitnessHom (G := G)) idx
  refine ⟨η ∘ consistentWitnessSol idx, (S.isSolution_comp_iff_of_injective_coeff η
    (Monoid.PushoutI.of_injective (fun i ↦ (consistentWitness_spec i).1) idx)
    (consistentWitnessSol idx) (consistentWitnessHom idx ∘ c) (ecStepHom G ∘ c) fun a ↦
      Monoid.PushoutI.of_apply_eq_base (consistentWitnessHom (G := G)) idx (c a)).mpr
      (consistentWitness_spec idx).2⟩

private def chainTr {G : ℕ → Type u} [∀ k, Group (G k)] (step : ∀ k, G k →* G (k + 1))
    {a b : ℕ} (hab : a ≤ b) : G a →* G b :=
  if h : a = b then h ▸ MonoidHom.id (G a)
  else
    have hsucc : b - 1 + 1 = b := by omega
    hsucc ▸ (step (b - 1)).comp (chainTr step (by omega : a ≤ b - 1))
termination_by b - a

@[local simp]
private theorem chainTr_refl {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) (a : ℕ) (h : a ≤ a) :
    chainTr step h = MonoidHom.id (G a) := by unfold chainTr; simp

private theorem chainTr_succ {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) {a b : ℕ} (hab : a ≤ b) (hab' : a ≤ b + 1) :
    chainTr step hab' = (step b).comp (chainTr step hab) := by
  have hne : a ≠ b + 1 := by omega
  conv_lhs => unfold chainTr
  simp only [hne, ↓reduceDIte]; rfl

private theorem chainTr_comp {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (chainTr step hbc).comp (chainTr step hab) = chainTr step (hab.trans hbc) := by
  induction hbc with
  | refl => rw [chainTr_refl, MonoidHom.id_comp]
  | @step c hbc ih =>
    rw [chainTr_succ step hbc, chainTr_succ step (hab.trans hbc), MonoidHom.comp_assoc, ih]

private theorem chainTr_apply_refl {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) (a : ℕ) (h : a ≤ a) (x : G a) :
    chainTr step h x = x := by simp

@[local simp]
private theorem chainTr_apply_comp {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : G a) :
    chainTr step hbc (chainTr step hab x) = chainTr step (hab.trans hbc) x :=
  DFunLike.congr_fun (chainTr_comp step hab hbc) x

private theorem chainTr_injective {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) (hstep : ∀ k, Function.Injective (step k))
    {a b : ℕ} (hab : a ≤ b) : Function.Injective (chainTr step hab) := by
  induction hab with
  | refl => rw [chainTr_refl]; exact Function.injective_id
  | @step b hab ih => rw [chainTr_succ step hab]; exact (hstep b).comp ih

private def chainSetoid {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) : Setoid (Σ k : ℕ, G k) where
  r p q := ∃ (r : ℕ) (h₁ : p.1 ≤ r) (h₂ : q.1 ≤ r),
    chainTr step h₁ p.2 = chainTr step h₂ q.2
  iseqv := {
    refl p := ⟨p.1, le_rfl, le_rfl, rfl⟩
    symm := fun ⟨r, h₁, h₂, heq⟩ ↦ ⟨r, h₂, h₁, heq.symm⟩
    trans := fun ⟨r₁, hp₁, hq₁, heq₁⟩ ⟨r₂, hq₂, hs₂, heq₂⟩ ↦
      ⟨max r₁ r₂, hp₁.trans (le_max_left _ _), hs₂.trans (le_max_right _ _), by
        rw [← chainTr_apply_comp step hp₁ (le_max_left r₁ r₂), heq₁,
          chainTr_apply_comp step hq₁ (le_max_left r₁ r₂),
          ← chainTr_apply_comp step hs₂ (le_max_right r₁ r₂), ← heq₂,
          chainTr_apply_comp step hq₂ (le_max_right r₁ r₂)]⟩ }

private def NatChainColimit {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) : Type u :=
  Quotient (chainSetoid step)

private def natChainMulAux {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) (p q : Σ k : ℕ, G k) : NatChainColimit step :=
  Quotient.mk (chainSetoid step)
    ⟨max p.1 q.1, chainTr step (le_max_left p.1 q.1) p.2 *
      chainTr step (le_max_right p.1 q.1) q.2⟩

private instance instGroupNatChainColimit {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) : Group (NatChainColimit step) where
  one := Quotient.mk (chainSetoid step) ⟨0, 1⟩
  inv := Quotient.lift (fun p ↦ Quotient.mk (chainSetoid step) ⟨p.1, p.2⁻¹⟩)
    fun _ _ ⟨r, h₁, h₂, heq⟩ ↦ Quotient.sound ⟨r, h₁, h₂, by rw [map_inv, map_inv, heq]⟩
  mul := Quotient.lift₂ (natChainMulAux step)
    fun p₁ q₁ p₂ q₂ ⟨r₁, hp₁, hp₂, heqp⟩ ⟨r₂, hq₁, hq₂, heqq⟩ ↦ Quotient.sound <| by
      let R := max (max p₁.1 q₁.1) (max (max p₂.1 q₂.1) (max r₁ r₂))
      have hL : max p₁.1 q₁.1 ≤ R := le_max_left _ _
      have hR : max p₂.1 q₂.1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      have hr₁ : r₁ ≤ R := by omega
      have hr₂ : r₂ ≤ R := by omega
      refine ⟨R, hL, hR, ?_⟩
      simp only [map_mul, chainTr_apply_comp]
      have h1 : chainTr step ((le_max_left p₁.1 q₁.1).trans hL) p₁.2 =
          chainTr step ((le_max_left p₂.1 q₂.1).trans hR) p₂.2 := by
        rw [← chainTr_apply_comp step hp₁ hr₁, heqp, chainTr_apply_comp step hp₂ hr₁]
      have h2 : chainTr step ((le_max_right p₁.1 q₁.1).trans hL) q₁.2 =
          chainTr step ((le_max_right p₂.1 q₂.1).trans hR) q₂.2 := by
        rw [← chainTr_apply_comp step hq₁ hr₂, heqq, chainTr_apply_comp step hq₂ hr₂]
      rw [h1, h2]
  one_mul x := Quotient.inductionOn x fun ⟨i, _⟩ ↦
    Quotient.sound ⟨max 0 i, le_rfl, le_max_right 0 i, by simp⟩
  mul_one x := Quotient.inductionOn x fun ⟨i, _⟩ ↦
    Quotient.sound ⟨max i 0, le_rfl, le_max_left i 0, by simp⟩
  inv_mul_cancel x := Quotient.inductionOn x fun ⟨i, _⟩ ↦
    Quotient.sound ⟨max i i, le_rfl, Nat.zero_le _, by simp⟩
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun ⟨i, _⟩ ⟨j, _⟩ ⟨k, _⟩ ↦ by
    have hassoc : max i (max j k) ≤ max (max i j) k := by omega
    exact Quotient.sound ⟨max (max i j) k, le_rfl, hassoc, by simp [mul_assoc]⟩

private def natChainIota {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) (k : ℕ) : G k →* NatChainColimit step where
  toFun x := Quotient.mk (chainSetoid step) ⟨k, x⟩
  map_one' := Quotient.sound ⟨k, le_rfl, Nat.zero_le k, by simp⟩
  map_mul' _ _ := Quotient.sound ⟨max k k, le_max_left k k, le_rfl, by simp⟩

private theorem natChainIota_comp_step {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) (k : ℕ) :
    (natChainIota step (k + 1)).comp (step k) = natChainIota step k := by
  ext x; refine Quotient.sound ⟨k + 1, le_rfl, Nat.le_succ k, ?_⟩
  rw [chainTr_apply_refl, chainTr_succ step le_rfl (Nat.le_succ k)]; simp

private theorem natChainIota_comp_chainTr {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) {a b : ℕ} (hab : a ≤ b) :
    (natChainIota step b).comp (chainTr step hab) = natChainIota step a := by
  ext x; exact Quotient.sound ⟨b, le_rfl, hab, by simp⟩

private theorem natChainIota_injective {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) (hstep : ∀ k, Function.Injective (step k)) (k : ℕ) :
    Function.Injective (natChainIota step k) := fun _ _ hxy ↦
  let ⟨_, h₁, _, heq⟩ := Quotient.exact hxy
  chainTr_injective step hstep h₁ heq

private theorem natChainIota_lift_fin {G : ℕ → Type u} [∀ k, Group (G k)]
    (step : ∀ k, G k →* G (k + 1)) :
    ∀ {m : ℕ} (c : Fin m → NatChainColimit step),
      ∃ (k : ℕ) (c₀ : Fin m → G k), natChainIota step k ∘ c₀ = c
  | 0, _ => ⟨0, Fin.elim0, funext fun i ↦ Fin.elim0 i⟩
  | m + 1, c => by
    obtain ⟨k₁, x₀, hx₀⟩ : ∃ k x, natChainIota step k x = c 0 :=
      Quotient.inductionOn (c 0) fun ⟨k, x⟩ ↦ ⟨k, x, rfl⟩
    obtain ⟨k₂, c', hc'⟩ := natChainIota_lift_fin step (fun i : Fin m ↦ c i.succ)
    refine ⟨max k₁ k₂, Fin.cons (chainTr step (le_max_left k₁ k₂) x₀)
      (fun i ↦ chainTr step (le_max_right k₁ k₂) (c' i)), funext fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp only [Function.comp_apply, Fin.cons_zero,
      Fin.cons_succ] <;> rw [← MonoidHom.comp_apply, natChainIota_comp_chainTr]
    · exact hx₀
    · exact congrFun hc' j

private noncomputable def ecChainObj (G₀ : Type u) [Group G₀] : ℕ → Σ H : Type u, Group H
  | 0 => ⟨G₀, inferInstance⟩
  | k + 1 => let prev := ecChainObj G₀ k; ⟨@ecStep prev.1 prev.2, @instGroupEcStep prev.1 prev.2⟩

private noncomputable def ecChainCarrier (G₀ : Type u) [Group G₀] (k : ℕ) : Type u :=
  (ecChainObj G₀ k).1

private noncomputable instance instGroupEcChainCarrier (G₀ : Type u) [Group G₀] (k : ℕ) :
    Group (ecChainCarrier G₀ k) := (ecChainObj G₀ k).2

private noncomputable def ecChainStep (G₀ : Type u) [Group G₀] (k : ℕ) :
    ecChainCarrier G₀ k →* ecChainCarrier G₀ (k + 1) :=
  @ecStepHom (ecChainCarrier G₀ k) (instGroupEcChainCarrier G₀ k)

private theorem ecChainStep_injective (G₀ : Type u) [Group G₀] (k : ℕ) :
    Function.Injective (ecChainStep G₀ k) :=
  @ecStepHom_injective (ecChainCarrier G₀ k) (instGroupEcChainCarrier G₀ k)

/-- **Scott's embedding theorem (1951)** (existentially closed form): every group `G : Type u`
embeds via an injective group homomorphism into an existentially closed group `G_star : Type u` in
the same universe. -/
theorem exists_embedding_isExistentiallyClosed (G : Type u) [Group G] :
    ∃ (G_star : Type u) (_ : Group G_star) (ι : G →* G_star),
      Function.Injective ι ∧ IsExistentiallyClosed G_star := by
  let G_star : Type u := NatChainColimit (ecChainStep G)
  refine ⟨G_star, inferInstance, natChainIota (ecChainStep G) 0,
    natChainIota_injective (ecChainStep G) (ecChainStep_injective G) 0, fun n m S c hcons ↦ ?_⟩
  obtain ⟨k, c₀, hc₀⟩ := natChainIota_lift_fin (ecChainStep G) c
  have hcons₀ : @EqIneqSystem.IsConsistentOver _ _ S
      (ecChainCarrier G k) (instGroupEcChainCarrier G k) c₀ := by
    obtain ⟨H, instH, j, v, hj, hsol⟩ := hcons
    refine ⟨H, instH, j.comp (natChainIota (ecChainStep G) k), v,
      hj.comp (natChainIota_injective (ecChainStep G) (ecChainStep_injective G) k), ?_⟩
    rwa [MonoidHom.coe_comp, Function.comp_assoc, hc₀]
  obtain ⟨v₁, hv₁⟩ := @ecStep_solves (ecChainCarrier G k) (instGroupEcChainCarrier G k)
    n m S c₀ hcons₀
  let ι_succ := natChainIota (ecChainStep G) (k + 1)
  refine ⟨ι_succ ∘ v₁, (S.isSolution_comp_iff_of_injective_coeff ι_succ
    (natChainIota_injective (ecChainStep G) (ecChainStep_injective G) (k + 1)) v₁
    (ecChainStep G k ∘ c₀) c fun a ↦ (DFunLike.congr_fun
      (natChainIota_comp_step (ecChainStep G) k) (c₀ a)).trans (congrFun hc₀ a)).mpr hv₁⟩

/-- **Scott's embedding theorem (1951)** (algebraically closed form): every group `G : Type u`
embeds via an injective group homomorphism into an algebraically closed group `G_star : Type u` in
the same universe. -/
theorem exists_embedding_isAlgebraicallyClosed (G : Type u) [Group G] :
    ∃ (G_star : Type u) (_ : Group G_star) (ι : G →* G_star),
      Function.Injective ι ∧ IsAlgebraicallyClosed G_star := by
  obtain ⟨G_star, instG, ι, hι, hEC⟩ := exists_embedding_isExistentiallyClosed G
  exact ⟨G_star, instG, ι, hι, isExistentiallyClosed_iff_isAlgebraicallyClosed.mp hEC⟩

/-- **Existence of existentially closed groups**: in every universe `u`, there exists an
existentially closed (hence nontrivial) group `G : Type u`. -/
theorem exists_isExistentiallyClosed : ∃ (G : Type u) (_ : Group G), IsExistentiallyClosed G :=
  let ⟨G_star, instG, _, _, hEC⟩ :=
    exists_embedding_isExistentiallyClosed (ULift.{u} (Multiplicative ℤ))
  ⟨G_star, instG, hEC⟩

/-- **Existence of algebraically closed groups**: in every universe `u`, there exists an
algebraically closed (hence nontrivial) group `G : Type u`. -/
theorem exists_isAlgebraicallyClosed : ∃ (G : Type u) (_ : Group G), IsAlgebraicallyClosed G :=
  let ⟨G_star, instG, _, _, hAC⟩ :=
    exists_embedding_isAlgebraicallyClosed (ULift.{u} (Multiplicative ℤ))
  ⟨G_star, instG, hAC⟩

end ScottTheorem

end Group
