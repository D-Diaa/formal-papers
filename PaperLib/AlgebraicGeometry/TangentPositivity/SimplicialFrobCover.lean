module

public import PaperLib.AlgebraicGeometry.TangentPositivity.DoubleComplex
public import PaperLib.AlgebraicGeometry.TangentPositivity.SimplicialTheta

/-!
# Simplicial Frobenius Covers and Twisted Čech–de Rham Double Complexes

This module provides total-cohomology decomposition when vertical differentials vanish, simplex
front/back splitting combinatorics, and the `SimplicialFrobCover` datum together with its twisted
Čech (`zeroDiffComplex`) and Frobenius Čech–de Rham (`deRhamComplex`) double complexes.

## Main definitions

- `AlgebraicGeometry.cohomTotEquivOfDvZero`: when `dv = 0`,
  `H^m(Tot D) ≃ ∏_{q ≤ m} H^{m - q}(D^{•, q})`.
- `AlgebraicGeometry.SimplicialFrobCover`: smooth `W₂`-lifts `Ã(α)` and mod-`p` reductions `A(α)`
  with étale coordinates over `k[X₀, …, X_{n-1}]`, functorial restrictions, local Frobenius lifts,
  and a line-bundle transition 1-cocycle `trans`.
- `AlgebraicGeometry.SimplicialFrobCover.zeroDiffComplex`: the twisted Čech double complex `D₀`.
- `AlgebraicGeometry.SimplicialFrobCover.deRhamComplex`: the Frobenius Čech–de Rham complex `D₁`.

## Main results

- `AlgebraicGeometry.finrank_tot_eq_sum_row_of_dv_zero`: finrank decomposition when `dv = 0`.
-/

public section

open scoped ExteriorAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Section 1: Total Cohomology When Vertical Differentials Vanish -/

section DvZero

variable {R : Type u} [CommRing R]

private lemma tot_d_eq_zero_iff_of_dv_zero {P Q : ℕ} (D : BoundedDoubleComplex R P Q)
    (hdv : ∀ p q, D.dv p q = 0) (m : ℕ) (x : D.tot.obj m) :
    D.tot.d m x = 0 ↔
      ∀ q : Fin (m + 1), D.dh (m - q.1) q.1 (x (BoundedDoubleComplex.totIdx (m - q.1) q.1
        (by omega))) = 0 := by
  constructor
  · intro hx q
    have hq0 := congrFun hx
      (BoundedDoubleComplex.totIdx (m - q.1 + 1) q.1 (by omega))
    rcases q with ⟨q, hqm⟩
    cases q with
    | zero =>
      rw [BoundedDoubleComplex.tot_d_apply_succ_zero] at hq0
      exact hq0
    | succ q' =>
      rw [BoundedDoubleComplex.tot_d_apply_succ_succ, hdv, LinearMap.zero_apply, smul_zero,
        add_zero] at hq0
      exact hq0
  · intro h
    funext ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩
    dsimp only at hpq
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        change D.tot.d m x (BoundedDoubleComplex.totIdx 0 (q' + 1) hpq) = 0
        rw [BoundedDoubleComplex.tot_d_apply_zero_succ, hdv, LinearMap.zero_apply]
    | succ p' =>
      have hqp : m - q = p' := by omega
      have hqlt : q < m + 1 := by omega
      have h' := h ⟨q, hqlt⟩
      cases q with
      | zero =>
        change D.tot.d m x (BoundedDoubleComplex.totIdx (p' + 1) 0 hpq) = 0
        rw [BoundedDoubleComplex.tot_d_apply_succ_zero]
        have heq : m - 0 = p' := hqp
        subst heq
        exact h'
      | succ q' =>
        change D.tot.d m x (BoundedDoubleComplex.totIdx (p' + 1) (q' + 1) hpq) = 0
        rw [BoundedDoubleComplex.tot_d_apply_succ_succ, hdv, LinearMap.zero_apply, smul_zero,
          add_zero]
        have heq : m - (q' + 1) = p' := hqp
        subst heq
        exact h'

/-- When all vertical differentials of `D` vanish, `H^m(Tot D)` is canonically isomorphic to the
product of the row cohomologies `H^{m - q}(D^{•, q})` over `q : Fin (m + 1)`. -/
def cohomTotEquivOfDvZero {P Q : ℕ} (D : BoundedDoubleComplex R P Q)
    (hdv : ∀ p q, D.dv p q = 0) (m : ℕ) :
    D.tot.cohom m ≃ₗ[R] ∀ q : Fin (m + 1), (D.rowComplex q.1).cohom (m - q.1) := by
  let toQ : LinearMap.ker (D.tot.d m) →ₗ[R]
      ∀ q : Fin (m + 1), (D.rowComplex q.1).cohom (m - q.1) :=
    { toFun := fun ⟨x, hx⟩ q ↦
        (D.rowComplex q.1).cohomMk (m - q.1)
          (x (BoundedDoubleComplex.totIdx (m - q.1) q.1 (by omega)))
          ((tot_d_eq_zero_iff_of_dv_zero D hdv m x).mp (LinearMap.mem_ker.mp hx) q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : D.tot.bdry m ≤ LinearMap.ker toQ := by
    intro ⟨x, hx⟩ hmem
    rw [LinearMap.mem_ker]
    funext q
    cases m with
    | zero =>
      rw [BoundedComplex.bdry_zero, Submodule.mem_bot] at hmem
      have hx0 : x = 0 := congrArg Subtype.val hmem
      have hxc : (D.rowComplex q.1).d (0 - q.1)
          (x (BoundedDoubleComplex.totIdx (0 - q.1) q.1 (by omega))) = 0 :=
        (tot_d_eq_zero_iff_of_dv_zero D hdv 0 x).mp (LinearMap.mem_ker.mp hx) q
      change (D.rowComplex q.1).cohomMk (0 - q.1)
        (x (BoundedDoubleComplex.totIdx (0 - q.1) q.1 (by omega))) hxc = 0
      have h0 : 0 - q.1 = 0 := Nat.zero_sub q.1
      have hmk0 : ∀ (r : ℕ) (hr : r = 0) (hrq : r + q.1 = 0)
          (hrc : (D.rowComplex q.1).d r (x (BoundedDoubleComplex.totIdx r q.1 hrq)) = 0),
          (D.rowComplex q.1).cohomMk r (x (BoundedDoubleComplex.totIdx r q.1 hrq)) hrc = 0 := by
        intro r hr hrq hrc; subst hr
        exact (BoundedComplex.cohomMk_eq_zero_zero (D.rowComplex q.1)
          (x (BoundedDoubleComplex.totIdx 0 q.1 hrq)) hrc).mpr (congrFun hx0 _)
      exact hmk0 (0 - q.1) h0 (by omega) hxc
    | succ m' =>
      rw [BoundedComplex.mem_bdry_succ] at hmem
      obtain ⟨y, hy⟩ := hmem
      have hy' : D.tot.d m' y = x := hy
      change (D.rowComplex q.1).cohomMk (m' + 1 - q.1)
        (x (BoundedDoubleComplex.totIdx (m' + 1 - q.1) q.1 (by omega)))
        ((tot_d_eq_zero_iff_of_dv_zero D hdv (m' + 1) x).mp (LinearMap.mem_ker.mp hx) q) = 0
      by_cases hqm : q.1 = m' + 1
      · have hq' : q = ⟨m' + 1, Nat.lt_succ_self _⟩ := Fin.ext hqm
        subst hq'
        have hsub0 : m' + 1 - (m' + 1) = 0 := Nat.sub_self _
        have hval : x (BoundedDoubleComplex.totIdx 0 (m' + 1) (Nat.zero_add _)) = 0 := by
          rw [← congrFun hy' (BoundedDoubleComplex.totIdx 0 (m' + 1) (Nat.zero_add _)),
            BoundedDoubleComplex.tot_d_apply_zero_succ, hdv, LinearMap.zero_apply]
        have hmk : ∀ (k : ℕ) (hk : k = 0) (hkq : k + (m' + 1) = m' + 1)
            (hxc : (D.rowComplex (m' + 1)).d k
              (x (BoundedDoubleComplex.totIdx k (m' + 1) hkq)) = 0),
            (D.rowComplex (m' + 1)).cohomMk k
              (x (BoundedDoubleComplex.totIdx k (m' + 1) hkq)) hxc = 0 := by
          intro k hk hkq hxc; subst hk
          exact (BoundedComplex.cohomMk_eq_zero_zero (D.rowComplex (m' + 1)) _ hxc).mpr hval
        exact hmk (m' + 1 - (m' + 1)) hsub0 (by omega) _
      · have hpos : ∃ p', m' + 1 - q.1 = p' + 1 := ⟨m' - q.1, by omega⟩
        obtain ⟨p', hp'⟩ := hpos
        have hval : D.dh p' q.1 (y (BoundedDoubleComplex.totIdx p' q.1 (by omega))) =
            x (BoundedDoubleComplex.totIdx (p' + 1) q.1 (by omega)) := by
          rw [← congrFun hy' (BoundedDoubleComplex.totIdx (p' + 1) q.1 (by omega))]
          rcases q with ⟨q, hql⟩
          cases q with
          | zero => rw [BoundedDoubleComplex.tot_d_apply_succ_zero]
          | succ q' =>
            rw [BoundedDoubleComplex.tot_d_apply_succ_succ, hdv, LinearMap.zero_apply, smul_zero,
              add_zero]
        have hmk : ∀ (k : ℕ) (hk : k = p' + 1) (hkq : k + q.1 = m' + 1)
            (hxc : (D.rowComplex q.1).d k (x (BoundedDoubleComplex.totIdx k q.1 hkq)) = 0),
            (D.rowComplex q.1).cohomMk k (x (BoundedDoubleComplex.totIdx k q.1 hkq)) hxc = 0 := by
          intro k hk hkq hxc
          subst hk
          exact (BoundedComplex.cohomMk_eq_zero_succ (D.rowComplex q.1) p' _ hxc).mpr
            ⟨y (BoundedDoubleComplex.totIdx p' q.1 (by omega)), hval⟩
        exact hmk (m' + 1 - q.1) hp' (by omega) _
  let fwd : D.tot.cohom m →ₗ[R]
      ∀ q : Fin (m + 1), (D.rowComplex q.1).cohom (m - q.1) :=
    Submodule.liftQ (D.tot.bdry m) toQ hle
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hx' : D.tot.d m x = 0 := LinearMap.mem_ker.mp hx
    change D.tot.cohomMk m x hx' = 0
    have hq0 : ∀ q : Fin (m + 1),
        (D.rowComplex q.1).cohomMk (m - q.1)
          (x (BoundedDoubleComplex.totIdx (m - q.1) q.1 (by omega)))
          ((tot_d_eq_zero_iff_of_dv_zero D hdv m x).mp hx' q) = 0 :=
      fun q ↦ congrFun hc q
    cases m with
    | zero =>
      rw [BoundedComplex.cohomMk_eq_zero_zero]
      funext ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩
      dsimp only at hpq
      have hp0 : p = 0 := by omega
      have hq0' : q = 0 := by omega
      subst hp0; subst hq0'
      have h0 := hq0 0
      exact (BoundedComplex.cohomMk_eq_zero_zero (D.rowComplex 0)
        (x (BoundedDoubleComplex.totIdx 0 0 hpq)) _).mp h0
    | succ m' =>
      rw [BoundedComplex.cohomMk_eq_zero_succ]
      have hex : ∀ pq : BoundedDoubleComplex.TotIdx m',
          ∃ y0 : D.obj pq.1.1.1 pq.1.2.1,
            D.dh pq.1.1.1 pq.1.2.1 y0 =
              x (BoundedDoubleComplex.totIdx (pq.1.1.1 + 1) pq.1.2.1
                (by have := pq.2; omega)) := by
        intro ⟨⟨⟨p', hp'⟩, ⟨q, hq⟩⟩, hpq⟩
        dsimp only at hpq
        have hqlt : q < m' + 2 := by omega
        have h0 := hq0 ⟨q, hqlt⟩
        have hsub : m' + 1 - q = p' + 1 := by omega
        have hget : ∀ (k : ℕ) (hk : k = p' + 1) (hkq : k + q = m' + 1)
            (hxc : (D.rowComplex q).d k (x (BoundedDoubleComplex.totIdx k q hkq)) = 0),
            (D.rowComplex q).cohomMk k (x (BoundedDoubleComplex.totIdx k q hkq)) hxc = 0 →
            ∃ y0 : D.obj p' q, D.dh p' q y0 = x (BoundedDoubleComplex.totIdx (p' + 1) q
              (by omega)) := by
          intro k hk hkq hxc hck
          subst hk
          exact (BoundedComplex.cohomMk_eq_zero_succ _ _ _ _).mp hck
        exact hget (m' + 1 - q) hsub (by omega) _ h0
      choose y hy using hex
      let y' : D.tot.obj m' := y
      refine ⟨y', ?_⟩
      funext ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩
      dsimp only at hpq
      cases p with
      | zero =>
        have hqm : q = m' + 1 := by omega
        subst hqm
        change D.tot.d m' y' (BoundedDoubleComplex.totIdx 0 (m' + 1) hpq) =
          x (BoundedDoubleComplex.totIdx 0 (m' + 1) hpq)
        rw [BoundedDoubleComplex.tot_d_apply_zero_succ, hdv, LinearMap.zero_apply]
        have h0 := hq0 ⟨m' + 1, Nat.lt_succ_self _⟩
        have hsub : m' + 1 - (m' + 1) = 0 := Nat.sub_self _
        have hget : ∀ (k : ℕ) (hk : k = 0) (hkq : k + (m' + 1) = m' + 1)
            (hxc : (D.rowComplex (m' + 1)).d k
              (x (BoundedDoubleComplex.totIdx k (m' + 1) hkq)) = 0),
            (D.rowComplex (m' + 1)).cohomMk k
              (x (BoundedDoubleComplex.totIdx k (m' + 1) hkq)) hxc = 0 →
            0 = x (BoundedDoubleComplex.totIdx 0 (m' + 1) hpq) := by
          intro k hk hkq hxc hck
          subst hk
          exact ((BoundedComplex.cohomMk_eq_zero_zero _ _ _).mp hck).symm
        exact hget (m' + 1 - (m' + 1)) hsub (by omega) _ h0
      | succ p' =>
        have hrec := hy (BoundedDoubleComplex.totIdx p' q (by omega))
        cases q with
        | zero =>
          change D.tot.d m' y' (BoundedDoubleComplex.totIdx (p' + 1) 0 hpq) =
            x (BoundedDoubleComplex.totIdx (p' + 1) 0 hpq)
          rw [BoundedDoubleComplex.tot_d_apply_succ_zero]
          exact hrec
        | succ q' =>
          change D.tot.d m' y' (BoundedDoubleComplex.totIdx (p' + 1) (q' + 1) hpq) =
            x (BoundedDoubleComplex.totIdx (p' + 1) (q' + 1) hpq)
          rw [BoundedDoubleComplex.tot_d_apply_succ_succ, hdv, LinearMap.zero_apply, smul_zero,
            add_zero]
          exact hrec
  · intro f
    have hrep : ∀ q : Fin (m + 1),
        ∃ z : LinearMap.ker ((D.rowComplex q.1).d (m - q.1)),
          Submodule.Quotient.mk z = f q :=
      fun q ↦ Submodule.Quotient.mk_surjective _ (f q)
    choose z hz using hrep
    let x : D.tot.obj m := fun pq ↦
      cast (by have := pq.2; rw [show m - pq.1.2.1 = pq.1.1.1 by omega] :
        D.obj (m - pq.1.2.1) pq.1.2.1 = D.obj pq.1.1.1 pq.1.2.1) (z pq.1.2).1
    have hx_apply : ∀ q : Fin (m + 1),
        x (BoundedDoubleComplex.totIdx (m - q.1) q.1 (by omega)) = (z q).1 := fun q ↦ by
      change cast rfl (z q).1 = (z q).1
      rfl
    have hxd : D.tot.d m x = 0 := by
      rw [tot_d_eq_zero_iff_of_dv_zero D hdv m x]
      intro q
      rw [hx_apply q]
      exact LinearMap.mem_ker.mp (z q).2
    refine ⟨D.tot.cohomMk m x hxd, ?_⟩
    funext q
    change (D.rowComplex q.1).cohomMk (m - q.1)
      (x (BoundedDoubleComplex.totIdx (m - q.1) q.1 (by omega)))
      ((tot_d_eq_zero_iff_of_dv_zero D hdv m x).mp hxd q) = f q
    rw [← hz q]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hx_apply q))

/-- When `dv = 0` over a field `k` and every row cohomology is finite-dimensional,
`dim_k H^m(Tot D) = ∑_{q ≤ m} dim_k H^{m - q}(D^{•, q})`. -/
theorem finrank_tot_eq_sum_row_of_dv_zero {k : Type u} [Field k] {P Q : ℕ}
    (D : BoundedDoubleComplex k P Q) (hdv : ∀ p q, D.dv p q = 0)
    (hfin : ∀ q p, FiniteDimensional k ((D.rowComplex q).cohom p)) (m : ℕ) :
    Module.finrank k (D.tot.cohom m) =
      ∑ q ∈ Finset.range (m + 1), Module.finrank k ((D.rowComplex q).cohom (m - q)) := by
  have _ : ∀ q : Fin (m + 1), FiniteDimensional k ((D.rowComplex q.1).cohom (m - q.1)) :=
    fun q ↦ hfin q.1 (m - q.1)
  rw [(cohomTotEquivOfDvZero D hdv m).finrank_eq, Module.finrank_pi_fintype,
    Fin.sum_univ_eq_sum_range (fun q ↦ Module.finrank k ((D.rowComplex q).cohom (m - q)))]

end DvZero

/-! ### Section 2: Simplex Inclusion and Front/Back Splitting -/

section SimplexSplit

/-- Vertex-set inclusion of simplices: every vertex of `α` appears among the vertices of `β`. -/
@[expose]
def Simplex.Sub {M r₁ r₂ : ℕ} (α : Simplex M r₁) (β : Simplex M r₂) : Prop :=
  ∀ i : Fin (r₁ + 1), ∃ j : Fin (r₂ + 1), α.1 i = β.1 j

lemma Simplex.Sub.exists_eq {M r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂}
    (h : α.Sub β) (i : Fin (r₁ + 1)) : ∃ j : Fin (r₂ + 1), α.1 i = β.1 j :=
  h i

lemma Simplex.Sub.refl {M r : ℕ} (α : Simplex M r) : α.Sub α :=
  fun i ↦ ⟨i, rfl⟩

lemma Simplex.Sub.trans {M r₁ r₂ r₃ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂}
    {γ : Simplex M r₃} (h₁ : α.Sub β) (h₂ : β.Sub γ) : α.Sub γ := fun i ↦ by
  obtain ⟨j, hj⟩ := h₁ i
  obtain ⟨l, hl⟩ := h₂ j
  exact ⟨l, hj.trans hl⟩

lemma Simplex.Sub.face {M r : ℕ} (β : Simplex M (r + 1)) (j : Fin (r + 2)) :
    (β.face j).Sub β :=
  fun i ↦ ⟨j.succAbove i, rfl⟩

/-- The front `r`-simplex `(γ 0, …, γ r)` of a `p'`-simplex `γ` (for `r ≤ p'`). -/
@[expose]
def Simplex.front {M p' : ℕ} (γ : Simplex M p') (r : ℕ) (hr : r ≤ p') : Simplex M r :=
  ⟨fun i ↦ γ.1 ⟨i.1, by omega⟩, fun _ _ hab ↦ γ.2 hab⟩

@[simp]
lemma Simplex.front_val {M p' : ℕ} (γ : Simplex M p') (r : ℕ) (hr : r ≤ p')
    (i : Fin (r + 1)) : (γ.front r hr).1 i = γ.1 ⟨i.1, by omega⟩ := rfl

lemma Simplex.Sub.front {M p' : ℕ} (γ : Simplex M p') (r : ℕ) (hr : r ≤ p') :
    (γ.front r hr).Sub γ :=
  fun i ↦ ⟨⟨i.1, by omega⟩, rfl⟩

lemma Simplex.front_self {M r : ℕ} (γ : Simplex M r) : γ.front r le_rfl = γ := by
  apply Subtype.ext; funext i; rfl

/-- The back `s`-simplex `(r, r + 1, …, r + s)` inside `Fin (p' + 1)` (for `r + s = p'`). -/
@[expose]
def backIdx {p' : ℕ} (r s : ℕ) (hrs : r + s = p') : Simplex (p' + 1) s :=
  ⟨fun j ↦ ⟨r + j.1, by omega⟩, fun _ _ hab ↦ by change r + _ < r + _; omega⟩

@[simp]
lemma backIdx_val {p' : ℕ} (r s : ℕ) (hrs : r + s = p') (j : Fin (s + 1)) :
    (backIdx r s hrs).1 j = ⟨r + j.1, by omega⟩ := rfl

lemma backIdx_zero (r : ℕ) : backIdx r 0 (Nat.add_zero r) = Simplex.single (Fin.last r) := by
  apply Subtype.ext; funext j; apply Fin.ext
  have hj : j.1 = 0 := by omega
  change r + j.1 = r
  omega

lemma front_face_of_le {M p'' : ℕ} (γ : Simplex M (p'' + 1)) (k : Fin (p'' + 2)) (r : ℕ)
    (hr : r ≤ p'') (hk : k.1 ≤ r) :
    (γ.face k).front r hr = (γ.front (r + 1) (by omega)).face ⟨k.1, by omega⟩ := by
  apply Subtype.ext; funext i
  simp only [Simplex.front_val, Simplex.face_val]
  apply congrArg γ.1; apply Fin.ext
  by_cases hi : i.1 < k.1
  · have h1 : (⟨i.1, by omega⟩ : Fin (p'' + 1)).castSucc < k := hi
    have h2 : i.castSucc < (⟨k.1, by omega⟩ : Fin (r + 2)) := hi
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    rfl
  · have h1 : k ≤ (⟨i.1, by omega⟩ : Fin (p'' + 1)).castSucc := by
      change k.1 ≤ i.1; omega
    have h2 : (⟨k.1, by omega⟩ : Fin (r + 2)) ≤ i.castSucc := by
      change k.1 ≤ i.1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
    rfl

lemma front_face_of_gt {M p'' : ℕ} (γ : Simplex M (p'' + 1)) (k : Fin (p'' + 2)) (r : ℕ)
    (hr : r ≤ p'') (hk : r < k.1) :
    (γ.face k).front r hr = γ.front r (by omega) := by
  apply Subtype.ext; funext i
  simp only [Simplex.front_val, Simplex.face_val]
  apply congrArg γ.1; apply Fin.ext
  have h1 : (⟨i.1, by omega⟩ : Fin (p'' + 1)).castSucc < k := by
    change i.1 < k.1; omega
  rw [Fin.succAbove_of_castSucc_lt _ _ h1]
  rfl

lemma front_face_last {M p'' : ℕ} (γ : Simplex M (p'' + 1)) (r : ℕ) (hr : r ≤ p'') :
    (γ.front (r + 1) (by omega)).face (Fin.last (r + 1)) = γ.front r (by omega) := by
  apply Subtype.ext; funext i
  simp only [Simplex.front_val, Simplex.face_val, Fin.succAbove_last]
  rfl

lemma succAbove_backIdx_of_le {p'' : ℕ} (k : Fin (p'' + 2)) (r s : ℕ) (hrs : r + s = p'')
    (hk : k.1 ≤ r) :
    (⟨k.succAbove ∘ (backIdx r s hrs).1,
      k.strictMono_succAbove.comp (backIdx r s hrs).2⟩ : Simplex (p'' + 2) s) =
      backIdx (r + 1) s (by omega) := by
  apply Subtype.ext; funext j; apply Fin.ext
  change (k.succAbove ⟨r + j.1, by omega⟩).1 = r + 1 + j.1
  have hle : k ≤ (⟨r + j.1, by omega⟩ : Fin (p'' + 1)).castSucc := by
    change k.1 ≤ r + j.1; omega
  rw [Fin.succAbove_of_le_castSucc _ _ hle]
  change r + j.1 + 1 = r + 1 + j.1
  omega

lemma succAbove_backIdx_of_gt {p'' : ℕ} (k : Fin (p'' + 2)) (r s : ℕ) (hrs : r + s = p'')
    (hk : r < k.1) :
    (⟨k.succAbove ∘ (backIdx r s hrs).1,
      k.strictMono_succAbove.comp (backIdx r s hrs).2⟩ : Simplex (p'' + 2) s) =
      (backIdx r (s + 1) (by omega)).face ⟨k.1 - r, by omega⟩ := by
  apply Subtype.ext; funext j; apply Fin.ext
  change (k.succAbove ⟨r + j.1, by omega⟩).1 =
    r + ((⟨k.1 - r, by omega⟩ : Fin (s + 2)).succAbove j).1
  by_cases hj : r + j.1 < k.1
  · have h1 : (⟨r + j.1, by omega⟩ : Fin (p'' + 1)).castSucc < k := hj
    have h2 : j.castSucc < (⟨k.1 - r, by omega⟩ : Fin (s + 2)) := by
      change j.1 < k.1 - r; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    rfl
  · have h1 : k ≤ (⟨r + j.1, by omega⟩ : Fin (p'' + 1)).castSucc := by
      change k.1 ≤ r + j.1; omega
    have h2 : (⟨k.1 - r, by omega⟩ : Fin (s + 2)) ≤ j.castSucc := by
      change k.1 - r ≤ j.1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
    change r + j.1 + 1 = r + (j.1 + 1)
    omega

lemma backIdx_face_zero {p'' : ℕ} (r s : ℕ) (hrs : r + s = p'') :
    (backIdx (p' := p'' + 1) r (s + 1) (by omega)).face 0 =
      backIdx (p' := p'' + 1) (r + 1) s (by omega) := by
  apply Subtype.ext; funext j; apply Fin.ext
  change r + (j.1 + 1) = r + 1 + j.1
  omega

end SimplexSplit

/-! ### Section 3: `SimplicialFrobCover` and Twisted Čech–de Rham Double Complexes -/

/-- Abstract simplicial Frobenius-lifting datum over a finite cover of size `M` in relative
dimension `n`, twisted by a line-bundle transition 1-cocycle `trans`. -/
structure SimplicialFrobCover (p : ℕ) [Fact p.Prime] (k W₂ : Type u) [Field k] [CharP k p]
    [CommRing W₂] [Algebra W₂ k] (hW : PrimeFieldModP2Lift p k W₂) (M n : ℕ) where
  /-- The smooth `W₂`-lift `Ã(α)` on each simplex `α`. -/
  lift : ∀ {r : ℕ}, Simplex M r → Type u
  /-- The mod-`p` `k`-algebra `A(α)` on each simplex `α`. -/
  ring : ∀ {r : ℕ}, Simplex M r → Type u
  /-- `CommRing` on `Ã(α)`. -/
  commRingLift : ∀ {r : ℕ} (α : Simplex M r), CommRing (lift α)
  /-- `CommRing` on `A(α)`. -/
  commRing : ∀ {r : ℕ} (α : Simplex M r), CommRing (ring α)
  /-- `W₂`-algebra structure on `Ã(α)`. -/
  algebraW2Lift : ∀ {r : ℕ} (α : Simplex M r), Algebra W₂ (lift α)
  /-- `W₂`-algebra structure on `A(α)`. -/
  algebraW2 : ∀ {r : ℕ} (α : Simplex M r), Algebra W₂ (ring α)
  /-- `k`-algebra structure on `A(α)`. -/
  algebraK : ∀ {r : ℕ} (α : Simplex M r), Algebra k (ring α)
  /-- Reduction algebra structure `Ã(α) → A(α)`. -/
  algebraLiftRing : ∀ {r : ℕ} (α : Simplex M r), Algebra (lift α) (ring α)
  /-- Scalar tower `W₂ → k → A(α)`. -/
  isScalarTowerW2K : ∀ {r : ℕ} (α : Simplex M r), IsScalarTower W₂ k (ring α)
  /-- Scalar tower `W₂ → Ã(α) → A(α)`. -/
  isScalarTowerW2Lift : ∀ {r : ℕ} (α : Simplex M r), IsScalarTower W₂ (lift α) (ring α)
  /-- `A(α) ≅ Ã(α) ⊗_{W₂} k`. -/
  isPushout : ∀ {r : ℕ} (α : Simplex M r), Algebra.IsPushout W₂ k (lift α) (ring α)
  /-- Smoothness of `Ã(α)` over `W₂`. -/
  smoothLift : ∀ {r : ℕ} (α : Simplex M r), Algebra.Smooth W₂ (lift α)
  /-- Étale coordinate algebra structure `k[X₀, …, X_{n-1}] → A(α)`. -/
  algebraPoly : ∀ {r : ℕ} (α : Simplex M r), Algebra (PolyRing k n) (ring α)
  /-- Scalar tower `k → k[X₀, …, X_{n-1}] → A(α)`. -/
  isScalarTowerPoly : ∀ {r : ℕ} (α : Simplex M r), IsScalarTower k (PolyRing k n) (ring α)
  /-- Étale coordinate property on `A(α)`. -/
  etalePoly : ∀ {r : ℕ} (α : Simplex M r), Algebra.Etale (PolyRing k n) (ring α)
  /-- Restriction map `Ã(α) →ₐ[W₂] Ã(β)` for `α.Sub β`. -/
  resLift : ∀ {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂},
    α.Sub β → (lift α →ₐ[W₂] lift β)
  /-- Restriction map `A(α) →ₐ[k] A(β)` for `α.Sub β`. -/
  res : ∀ {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂},
    α.Sub β → (ring α →ₐ[k] ring β)
  /-- Compatibility of `res` and `resLift` with mod-`p` reduction. -/
  res_compat : ∀ {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂} (h : α.Sub β) (x : lift α),
    res h (algebraMap (lift α) (ring α) x) = algebraMap (lift β) (ring β) (resLift h x)
  /-- Identity law for `res`. -/
  res_refl : ∀ {r : ℕ} (α : Simplex M r) (x : ring α), res (Simplex.Sub.refl α) x = x
  /-- Composition law for `res`. -/
  res_comp : ∀ {r₁ r₂ r₃ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂} {γ : Simplex M r₃}
    (h₁ : α.Sub β) (h₂ : β.Sub γ) (x : ring α),
    res h₂ (res h₁ x) = res (h₁.trans h₂) x
  /-- Local Frobenius lifts on `Ã(α)`, one per vertex of `α`. -/
  frobLift : ∀ {r : ℕ} (α : Simplex M r), Fin (r + 1) → (lift α →ₐ[W₂] lift α)
  /-- Each `frobLift α j` is a Frobenius lift mod `p`. -/
  isFrobLift : ∀ {r : ℕ} (α : Simplex M r) (j : Fin (r + 1)),
    IsFrobLift p (lift α) (ring α) (frobLift α j)
  /-- Restriction commutes with matching vertex Frobenius lifts. -/
  frobLift_natural : ∀ {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂} (h : α.Sub β)
    (i : Fin (r₁ + 1)) (j : Fin (r₂ + 1)), α.1 i = β.1 j →
    ∀ x : lift α, resLift h (frobLift α i x) = frobLift β j (resLift h x)
  /-- Transition function `g(β 0, β 1)|_{U_β}` on `(r + 1)`-simplices. -/
  trans : ∀ {r : ℕ} (β : Simplex M (r + 1)), ring β
  /-- Compatibility of `trans` under restriction preserving the first two vertices. -/
  trans_res : ∀ {r₁ r₂ : ℕ} {β₁ : Simplex M (r₁ + 1)} {β₂ : Simplex M (r₂ + 1)}
    (h : β₁.Sub β₂), β₁.1 0 = β₂.1 0 → β₁.1 1 = β₂.1 1 → res h (trans β₁) = trans β₂
  /-- 1-cocycle identity `g(0, 1) * g(1, 2) = g(0, 2)` on `(r + 2)`-simplices. -/
  trans_cocycle : ∀ {r : ℕ} (γ : Simplex M (r + 2)),
    trans γ * res (Simplex.Sub.face γ 0) (trans (γ.face 0)) =
      res (Simplex.Sub.face γ 1) (trans (γ.face 1))

namespace SimplicialFrobCover

attribute [instance] commRingLift commRing algebraW2Lift algebraW2 algebraK algebraLiftRing
  isScalarTowerW2K isScalarTowerW2Lift isPushout smoothLift algebraPoly isScalarTowerPoly
  etalePoly

variable {p : ℕ} [hp : Fact p.Prime] {k W₂ : Type u} [Field k] [CharP k p]
  [CommRing W₂] [Algebra W₂ k] {hW : PrimeFieldModP2Lift p k W₂} {M n : ℕ}
  (D : SimplicialFrobCover p k W₂ hW M n)

/-- `k`-module structure on `FrobMod p k (D.ring α) N` obtained by restricting scalars along
`algebraMap k (D.ring α)`. -/
instance instModuleKFrobMod {r : ℕ} (α : Simplex M r) (N : Type u)
    [AddCommGroup N] [Module (D.ring α) N] :
    Module k (FrobMod p k (D.ring α) N) :=
  Module.compHom (FrobMod p k (D.ring α) N) (algebraMap k (D.ring α))

/-- Scalar tower `k → D.ring α → FrobMod p k (D.ring α) N`. -/
instance instIsScalarTowerKFrobMod {r : ℕ} (α : Simplex M r) (N : Type u)
    [AddCommGroup N] [Module (D.ring α) N] :
    IsScalarTower k (D.ring α) (FrobMod p k (D.ring α) N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Induced `k`-linear map on `FrobMod` exterior powers along `D.res h`. -/
def frobExtPowerMap {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂} (h : α.Sub β) (q : ℕ) :
    FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k]) →ₗ[k]
      FrobMod p k (D.ring β) (⋀[D.ring β]^q Ω[D.ring β⁄k]) where
  toFun x := FrobMod.mk (extPowerMap k (D.ring α) (D.res h) q x.val)
  map_add' x y := FrobMod.ext (by simp only [FrobMod.add_val, map_add])
  map_smul' c x := FrobMod.ext (by
    simp only [RingHom.id_apply]
    change extPowerMap k (D.ring α) (D.res h) q
        ((algebraMap k (D.ring α) c • x).val) =
      (algebraMap k (D.ring β) c • FrobMod.mk (extPowerMap k (D.ring α) (D.res h) q x.val)).val
    rw [FrobMod.smul_val, FrobMod.smul_val, FrobMod.val_mk, extPowerMap_smul, map_pow,
      (D.res h).commutes])

@[simp]
lemma frobExtPowerMap_val {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂} (h : α.Sub β)
    (q : ℕ) (x : FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])) :
    (D.frobExtPowerMap h q x).val = extPowerMap k (D.ring α) (D.res h) q x.val := by rfl

lemma frobExtPowerMap_smul {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂} (h : α.Sub β)
    (q : ℕ) (a : D.ring α) (x : FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])) :
    D.frobExtPowerMap h q (a • x) = D.res h a • D.frobExtPowerMap h q x := by
  apply FrobMod.ext
  rw [frobExtPowerMap_val, FrobMod.smul_val, FrobMod.smul_val, frobExtPowerMap_val,
    extPowerMap_smul, map_pow]

lemma frobExtPowerMap_comp {r₁ r₂ r₃ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂}
    {γ : Simplex M r₃} (h₁ : α.Sub β) (h₂ : β.Sub γ) (q : ℕ)
    (x : FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])) :
    D.frobExtPowerMap h₂ q (D.frobExtPowerMap h₁ q x) = D.frobExtPowerMap (h₁.trans h₂) q x := by
  apply FrobMod.ext
  rw [frobExtPowerMap_val, frobExtPowerMap_val, frobExtPowerMap_val, ← extPowerMap_comp]
  have hfg : (D.res h₂).comp (D.res h₁) = D.res (h₁.trans h₂) :=
    AlgHom.ext fun a ↦ D.res_comp h₁ h₂ a
  rw [hfg]

lemma extPowerMap_res_refl {r : ℕ} (α : Simplex M r) (q : ℕ)
    (x : ⋀[D.ring α]^q Ω[D.ring α⁄k]) :
    extPowerMap k (D.ring α) (D.res (Simplex.Sub.refl α)) q x = x := by
  have hid : D.res (Simplex.Sub.refl α) = AlgHom.id k (D.ring α) :=
    AlgHom.ext (D.res_refl α)
  rw [hid, extPowerMap_id]

lemma extPowerMap_res_comp {r₁ r₂ r₃ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂}
    {γ : Simplex M r₃} (h₁ : α.Sub β) (h₂ : β.Sub γ) (q : ℕ)
    (x : ⋀[D.ring α]^q Ω[D.ring α⁄k]) :
    extPowerMap k (D.ring β) (D.res h₂) q (extPowerMap k (D.ring α) (D.res h₁) q x) =
      extPowerMap k (D.ring α) (D.res (h₁.trans h₂)) q x := by
  rw [← extPowerMap_comp]
  have hfg : (D.res h₂).comp (D.res h₁) = D.res (h₁.trans h₂) :=
    AlgHom.ext fun a ↦ D.res_comp h₁ h₂ a
  rw [hfg]

lemma frobExtPowerMap_frobExtDeriv {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂}
    (h : α.Sub β) (q : ℕ) (x : FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])) :
    D.frobExtPowerMap h (q + 1) (frobExtDeriv p k (D.ring α) q x) =
      frobExtDeriv p k (D.ring β) q (D.frobExtPowerMap h q x) := by
  apply FrobMod.ext
  rw [frobExtPowerMap_val, frobExtDeriv_val, frobExtDeriv_val, frobExtPowerMap_val,
    extPowerMap_extDeriv]

private lemma sign_predAbove_succAbove {q : ℕ} (i : Fin (q + 3)) (j : Fin (q + 2)) :
    (-1 : ℤ) ^ ((i.succAbove j).1 + (j.predAbove i).1) = -((-1 : ℤ) ^ (i.1 + j.1)) := by
  rcases Fin.lt_or_le j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have hlt : j.1 < i.1 := h
    have heq : i.1 + j.1 = (j.1 + (i.1 - 1)) + 1 := by omega
    rw [Fin.val_castSucc, Fin.val_pred, heq, pow_succ, mul_neg_one, neg_neg]
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have hle : i.1 ≤ j.1 := h
    have heq : (j.1 + 1) + i.1 = (i.1 + j.1) + 1 := by omega
    rw [Fin.val_succ, Fin.coe_castPred, heq, pow_succ, mul_neg_one]

private lemma trans_pair_eq {r : ℕ} (γ : Simplex M (r + 2)) (i : Fin (r + 3))
    (j : Fin (r + 2)) :
    (if i.succAbove j = 0 then D.trans γ else 1) *
        (if j.predAbove i = 0 then
          D.res (Simplex.Sub.face γ (i.succAbove j)) (D.trans (γ.face (i.succAbove j))) else 1) =
      (if i = 0 then D.trans γ else 1) *
        (if j = 0 then D.res (Simplex.Sub.face γ i) (D.trans (γ.face i)) else 1) := by
  by_cases hi0 : i = 0
  · subst hi0
    have hne : (0 : Fin (r + 3)).succAbove j ≠ 0 := by
      rw [Fin.succAbove_zero]; exact Fin.succ_ne_zero j
    have hp0 : j.predAbove (0 : Fin (r + 3)) = 0 := by
      have hle : (0 : Fin (r + 3)) ≤ j.castSucc := Fin.zero_le _
      rw [Fin.predAbove_of_le_castSucc _ _ hle]; rfl
    simp only [hne, hp0, ↓reduceIte, one_mul]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Fin.succAbove_zero, Fin.succ_zero_eq_one]
      exact (D.trans_cocycle γ).symm
    · simp only [hj0, ↓reduceIte, mul_one, Fin.succAbove_zero]
      have h0 : (γ.face j.succ).1 0 = γ.1 0 := by
        rw [Simplex.face_val, Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]; rfl
      have h1 : (γ.face j.succ).1 1 = γ.1 1 := by
        have hlt : (1 : Fin (r + 2)).castSucc < j.succ := by
          have : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
          change 1 < j.1 + 1; omega
        rw [Simplex.face_val, Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      exact D.trans_res (Simplex.Sub.face γ j.succ) h0 h1
  · by_cases hj0 : j = 0
    · subst hj0
      have h0lt : (0 : Fin (r + 2)).castSucc < i :=
        Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      have hsa : i.succAbove 0 = 0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ h0lt]; rfl
      simp only [hi0, hsa, ↓reduceIte, one_mul]
      by_cases hi1 : i = 1
      · subst hi1
        have hp0 : (0 : Fin (r + 2)).predAbove 1 = 0 := by
          rw [Fin.predAbove_of_castSucc_lt _ _ h0lt]; rfl
        simp only [hp0, ↓reduceIte]
        exact D.trans_cocycle γ
      · have hpne : (0 : Fin (r + 2)).predAbove i ≠ 0 := by
          rw [Fin.predAbove_of_castSucc_lt _ _ h0lt]
          intro h
          have hi1' : i.1 - 1 = 0 := congrArg Fin.val h
          have hi0' : i.1 ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
          exact hi1 (Fin.ext (by change i.1 = 1; omega))
        simp only [hpne, ↓reduceIte, mul_one]
        have hi2 : 2 ≤ i.1 := by
          have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have h1' : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          omega
        have h0 : (γ.face i).1 0 = γ.1 0 := by
          rw [Simplex.face_val, Fin.succAbove_of_castSucc_lt _ _ (by change 0 < i.1; omega)]; rfl
        have h1 : (γ.face i).1 1 = γ.1 1 := by
          rw [Simplex.face_val, Fin.succAbove_of_castSucc_lt _ _ (by change 1 < i.1; omega)]; rfl
        exact (D.trans_res (Simplex.Sub.face γ i) h0 h1).symm
    · have hsa : i.succAbove j ≠ 0 := by
        intro h
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 ↦ hj0 (Fin.ext h0))
        rcases Fin.lt_or_le j.castSucc i with hlt | hle
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h
          exact absurd (congrArg Fin.val h) (by change j.1 ≠ 0; omega)
        · rw [Fin.succAbove_of_le_castSucc _ _ hle] at h
          exact Fin.succ_ne_zero j h
      have hpa : j.predAbove i ≠ 0 := by
        intro h
        rcases Fin.lt_or_le j.castSucc i with hlt | hle
        · rw [Fin.predAbove_of_castSucc_lt _ _ hlt] at h
          have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 ↦ hj0 (Fin.ext h0))
          have hilt : j.1 < i.1 := hlt
          have h0 : i.1 - 1 = 0 := congrArg Fin.val h
          omega
        · rw [Fin.predAbove_of_le_castSucc _ _ hle] at h
          exact hi0 (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [hi0, hj0, hsa, hpa, ↓reduceIte]

private lemma twisted_cech_sq_zero {F : ∀ {r : ℕ}, Simplex M r → Type u}
    [∀ {r} (α : Simplex M r), AddCommGroup (F α)]
    [∀ {r} (α : Simplex M r), Module (D.ring α) (F α)]
    (mapF : ∀ {r₁ r₂} {α : Simplex M r₁} {β : Simplex M r₂}, α.Sub β → F α →ₗ[ℤ] F β)
    (mapF_smul : ∀ {r₁ r₂} {α : Simplex M r₁} {β : Simplex M r₂} (h : α.Sub β)
      (a : D.ring α) (x : F α), mapF h (a • x) = D.res h a • mapF h x)
    (mapF_comp : ∀ {r₁ r₂ r₃} {α : Simplex M r₁} {β : Simplex M r₂} {γ : Simplex M r₃}
      (h₁ : α.Sub β) (h₂ : β.Sub γ) (x : F α), mapF h₂ (mapF h₁ x) = mapF (h₁.trans h₂) x)
    {r : ℕ} (c : ∀ α : Simplex M r, F α) (γ : Simplex M (r + 2)) :
    (∑ i : Fin (r + 3), (-1 : ℤ) ^ i.1 •
      (if i = 0 then D.trans γ else 1) •
      mapF (Simplex.Sub.face γ i)
        (∑ j : Fin (r + 2), (-1 : ℤ) ^ j.1 •
          (if j = 0 then D.trans (γ.face i) else 1) •
          mapF (Simplex.Sub.face (γ.face i) j) (c ((γ.face i).face j)))) = 0 := by
  let G : Fin (r + 3) × Fin (r + 2) → F γ := fun pq ↦
    (-1 : ℤ) ^ (pq.1.1 + pq.2.1) •
      ((if pq.1 = 0 then D.trans γ else 1) *
        (if pq.2 = 0 then D.res (Simplex.Sub.face γ pq.1) (D.trans (γ.face pq.1)) else 1)) •
      mapF ((Simplex.Sub.face (γ.face pq.1) pq.2).trans (Simplex.Sub.face γ pq.1))
        (c ((γ.face pq.1).face pq.2))
  have hsum : (∑ i : Fin (r + 3), (-1 : ℤ) ^ i.1 •
      (if i = 0 then D.trans γ else 1) •
      mapF (Simplex.Sub.face γ i)
        (∑ j : Fin (r + 2), (-1 : ℤ) ^ j.1 •
          (if j = 0 then D.trans (γ.face i) else 1) •
          mapF (Simplex.Sub.face (γ.face i) j) (c ((γ.face i).face j)))) =
      ∑ pq : Fin (r + 3) × Fin (r + 2), G pq := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, mapF_smul, mapF_comp,
      smul_comm (if i = 0 then D.trans γ else 1) ((-1 : ℤ) ^ j.1),
      ← mul_zsmul, ← pow_add, smul_smul]
    congr 2
    split_ifs <;> simp
  rw [hsum]
  let τ : Fin (r + 3) × Fin (r + 2) → Fin (r + 3) × Fin (r + 2) :=
    fun pq ↦ (pq.1.succAbove pq.2, pq.2.predAbove pq.1)
  have hres_eq : ∀ {α₁ α₂ : Simplex M r} (_ : α₁ = α₂) (h₁ : α₁.Sub γ) (h₂ : α₂.Sub γ),
      mapF h₁ (c α₁) = mapF h₂ (c α₂) := by
    rintro _ _ rfl _ _; rfl
  have hGτ : ∀ pq, G (τ pq) = -G pq := by
    intro ⟨i, j⟩
    dsimp only [G, τ]
    rw [sign_predAbove_succAbove i j, neg_zsmul, trans_pair_eq D γ i j]
    congr 3
    exact hres_eq (Simplex.face_face γ i j) _ _
  let A : Finset (Fin (r + 3) × Fin (r + 2)) :=
    Finset.univ.filter fun pq ↦ pq.2.castSucc < pq.1
  let B : Finset (Fin (r + 3) × Fin (r + 2)) :=
    Finset.univ.filter fun pq ↦ ¬ (pq.2.castSucc < pq.1)
  have hpart : (∑ pq : Fin (r + 3) × Fin (r + 2), G pq) =
      (∑ pq ∈ A, G pq) + ∑ pq ∈ B, G pq :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun pq ↦ pq.2.castSucc < pq.1) G).symm
  have hAB : ∑ pq ∈ B, G pq = ∑ pq ∈ A, G (τ pq) := by
    refine (Finset.sum_nbij' τ τ ?_ ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro ⟨i, j⟩ hpq
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, τ] at hpq ⊢
      rw [Fin.succAbove_of_castSucc_lt _ _ hpq, Fin.predAbove_of_castSucc_lt _ _ hpq]
      intro hlt
      have h1 : j.1 < i.1 := hpq
      have h2 : i.1 - 1 < j.1 := by simpa [Fin.lt_def] using hlt
      omega
    · intro ⟨i, j⟩ hpq
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, τ] at hpq ⊢
      rw [Fin.succAbove_of_le_castSucc _ _ hpq, Fin.predAbove_of_le_castSucc _ _ hpq]
      have h1 : i.1 ≤ j.1 := hpq
      change i.1 < j.1 + 1
      omega
    · intro ⟨i, j⟩ _
      exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
        (Fin.predAbove_predAbove_succAbove i j)
    · intro ⟨i, j⟩ _
      exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
        (Fin.predAbove_predAbove_succAbove i j)
  rw [hpart, hAB]
  simp_rw [hGτ, Finset.sum_neg_distrib, add_neg_cancel]

/-- The twisted Čech double complex `D₀` with zero vertical differential:
`D₀^{r, q} = ∏_{α : Simplex M r} ⋀^q Ω_{A(α)/k}`. -/
@[expose]
def zeroDiffComplex : BoundedDoubleComplex k M (n + 1) where
  obj r q := ∀ α : Simplex M r, ⋀[D.ring α]^q Ω[D.ring α⁄k]
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  dh r q :=
    { toFun := fun c β ↦
        ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.1 •
          (if j = 0 then D.trans β else 1) •
          extPowerMap k (D.ring (β.face j)) (D.res (Simplex.Sub.face β j)) q (c (β.face j))
      map_add' := fun c₁ c₂ ↦ by
        funext β
        simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        funext β
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [LinearMap.map_smul, smul_comm (if j = 0 then D.trans β else 1) a, smul_comm] }
  dv _ _ := 0
  dh_comp_dh r q c := by
    funext γ
    exact twisted_cech_sq_zero D
      (F := fun {r'} α ↦ ⋀[D.ring α]^q Ω[D.ring α⁄k])
      (fun h ↦ (extPowerMap k (D.ring _) (D.res h) q).restrictScalars ℤ)
      (fun h a x ↦ extPowerMap_smul k (D.ring _) (D.res h) q a x)
      (fun h₁ h₂ x ↦ D.extPowerMap_res_comp h₁ h₂ q x) c γ
  dv_comp_dv _ _ _ := rfl
  dh_dv _ _ _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  vanish_h r _ hr := by
    have _ : IsEmpty (Simplex M r) := Simplex.isEmpty_of_le hr
    exact inferInstance
  vanish_v r q hq := by
    have _ : ∀ α : Simplex M r, Subsingleton (⋀[D.ring α]^q Ω[D.ring α⁄k]) :=
      fun α ↦ subsingleton_exteriorPower_of_etale_poly k n (D.ring α) q hq
    exact inferInstance

/-- Horizontal Čech differential of `D.deRhamComplex`. -/
@[expose]
def deRhamDH (r q : ℕ) :
    (∀ α : Simplex M r, FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])) →ₗ[k]
      (∀ β : Simplex M (r + 1), FrobMod p k (D.ring β) (⋀[D.ring β]^q Ω[D.ring β⁄k])) where
  toFun c β :=
    ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.1 •
      (if j = 0 then D.trans β else 1) •
      D.frobExtPowerMap (Simplex.Sub.face β j) q (c (β.face j))
  map_add' c₁ c₂ := by
    funext β
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext β
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, smul_comm (if j = 0 then D.trans β else 1) a, smul_comm]

/-- Vertical Frobenius de Rham differential of `D.deRhamComplex`. -/
@[expose]
def deRhamDV (r q : ℕ) :
    (∀ α : Simplex M r, FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])) →ₗ[k]
      (∀ α : Simplex M r, FrobMod p k (D.ring α) (⋀[D.ring α]^(q + 1) Ω[D.ring α⁄k])) where
  toFun c α := frobExtDeriv p k (D.ring α) q (c α)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' a c := funext fun α ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply]
    change frobExtDeriv p k (D.ring α) q (algebraMap k (D.ring α) a • c α) =
      algebraMap k (D.ring α) a • frobExtDeriv p k (D.ring α) q (c α)
    exact LinearMap.map_smul _ _ _

/-- The twisted Frobenius Čech–de Rham double complex `D₁`:
`D₁^{r, q} = ∏_{α : Simplex M r} FrobMod p k A(α) (⋀^q Ω_{A(α)/k})`. -/
@[expose]
def deRhamComplex : BoundedDoubleComplex k M (n + 1) where
  obj r q := ∀ α : Simplex M r, FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  dh := D.deRhamDH
  dv := D.deRhamDV
  dh_comp_dh r q c := by
    funext γ
    exact twisted_cech_sq_zero D
      (F := fun {r'} α ↦ FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k]))
      (fun h ↦ (D.frobExtPowerMap h q).restrictScalars ℤ)
      (fun h a x ↦ D.frobExtPowerMap_smul h q a x)
      (fun h₁ h₂ x ↦ D.frobExtPowerMap_comp h₁ h₂ q x) c γ
  dv_comp_dv r q c := funext fun α ↦ by
    apply FrobMod.ext
    change (frobExtDeriv p k (D.ring α) (q + 1) (frobExtDeriv p k (D.ring α) q (c α))).val = 0
    rw [frobExtDeriv_val, frobExtDeriv_val]
    exact extDeriv_comp_extDeriv k (D.ring α) q (c α).val
  dh_dv r q c := by
    funext β
    change frobExtDeriv p k (D.ring β) q
        (∑ j : Fin (r + 2), (-1 : ℤ) ^ j.1 •
          (if j = 0 then D.trans β else 1) •
          D.frobExtPowerMap (Simplex.Sub.face β j) q (c (β.face j))) =
      ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.1 •
        (if j = 0 then D.trans β else 1) •
        D.frobExtPowerMap (Simplex.Sub.face β j) (q + 1)
          (frobExtDeriv p k (D.ring (β.face j)) q (c (β.face j)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, LinearMap.map_smul, D.frobExtPowerMap_frobExtDeriv]
  vanish_h r _ hr := by
    have _ : IsEmpty (Simplex M r) := Simplex.isEmpty_of_le hr
    exact inferInstance
  vanish_v r q hq := by
    have _ : ∀ α : Simplex M r,
        Subsingleton (FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])) := fun α ↦ by
      have _ : Subsingleton (⋀[D.ring α]^q Ω[D.ring α⁄k]) :=
        subsingleton_exteriorPower_of_etale_poly k n (D.ring α) q hq
      exact ⟨fun a b ↦ FrobMod.ext (Subsingleton.elim _ _)⟩
    exact inferInstance


end SimplicialFrobCover

end

end AlgebraicGeometry
