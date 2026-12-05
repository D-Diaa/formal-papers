module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.Topology.Surface.SurfaceGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.LimitGroup.ResiduallyFree
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PushoutI
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Centralizer
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.LimitGroup.CentralizerExtension.Discrimination
import TauCeti.GroupTheory.PLowerCentralSeries
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Cyclic Extensions, Baumslag Rigidity, and Residual Freeness of Surface Groups

This module provides cyclic-extension group theory and surface-group residual-freeness
infrastructure supporting Ivanov's torsion-freeness theorem for capped Torelli subgroups. It
constructs explicit finite-index cyclic extensions `CyclicExt` from an outer automorphism of
prime-power order, establishes Baumslag-type torsion-freeness for cyclic extensions of residually
free centerless groups, and proves full residual freeness and trivial center for bordered and
closed higher-genus orientable surface groups `Orientable g r`.

## Main declarations

* `TauCeti.SurfaceGroup.Orientable.CyclicExt`, `CyclicExt.instGroup`, `CyclicExt.inl`,
  `CyclicExt.inl_injective`, `CyclicExt.toZMod`, `CyclicExt.toZMod_apply`, `CyclicExt.toZMod_inl`,
  `CyclicExt.mem_range_inl_iff_toZMod_eq_one`, `CyclicExt.gen`, `CyclicExt.toZMod_gen`,
  `CyclicExt.gen_mul_inl`, `CyclicExt.eq_inl_mul_gen_pow`, `CyclicExt.inl_mul_gen_pow`,
  `CyclicExt.eq_gen_pow_mul_inl`: explicit cyclic extension of `G` by `ZMod n` associated to an
  automorphism `θ` satisfying `θ z = z` and `θ ^ n = MulAut.conj z`.
* `TauCeti.SurfaceGroup.Orientable.apply_eq_self_of_pow_eq_conj`,
  `TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_cyclicExt`: fixed-point rigidity and
  torsion-freeness of cyclic extensions of residually free centerless groups.
* `TauCeti.SurfaceGroup.Orientable.isFullyResiduallyFree_one`,
  `TauCeti.SurfaceGroup.Orientable.center_eq_bot_of_one`,
  `TauCeti.SurfaceGroup.Orientable.isFullyResiduallyFree_zero`,
  `TauCeti.SurfaceGroup.Orientable.center_eq_bot_of_zero`: full residual freeness and center
  triviality for `Orientable g 1` (`g ≥ 1`) and `Orientable g 0` (`g ≥ 2`).
-/

open scoped commutatorElement

namespace TauCeti.SurfaceGroup.Orientable

section CyclicExt

variable {G : Type*} [Group G] {θ : MulAut G} {z : G} {n : ℕ}
  {hn : 0 < n} {hθz : θ z = z} {hθn : θ ^ n = MulAut.conj z}

/-- Cyclic extension of `G` by `ZMod n` on `G × Fin n`. -/
@[ext]
public structure CyclicExt (θ : MulAut G) (z : G) (n : ℕ)
    (hn : 0 < n) (hθz : θ z = z) (hθn : θ ^ n = MulAut.conj z) where
  /-- Coordinate in `G`. -/
  fst : G
  /-- Coset coordinate in `Fin n`. -/
  snd : Fin n

namespace CyclicExt

/-- Group structure on `CyclicExt θ z n hn hθz hθn` given by the twisted cocycle multiplication
associated to `(θ, z)`. -/
public instance instGroup : Group (CyclicExt θ z n hn hθz hθn) :=
  let m (x y : CyclicExt θ z n hn hθz hθn) : CyclicExt θ z n hn hθz hθn :=
    if h : x.snd.val + y.snd.val < n then
      ⟨x.fst * (θ ^ x.snd.val) y.fst, ⟨x.snd.val + y.snd.val, h⟩⟩
    else ⟨x.fst * (θ ^ x.snd.val) y.fst * z, ⟨x.snd.val + y.snd.val - n, by omega⟩⟩
  let o : CyclicExt θ z n hn hθz hθn := ⟨1, ⟨0, hn⟩⟩
  let iv (x : CyclicExt θ z n hn hθz hθn) : CyclicExt θ z n hn hθz hθn :=
    if h : x.snd.val = 0 then ⟨x.fst⁻¹, ⟨0, hn⟩⟩
    else ⟨z⁻¹ * (θ ^ (n - x.snd.val)) x.fst⁻¹, ⟨n - x.snd.val, by omega⟩⟩
  { mul := m, one := o, inv := iv
    mul_assoc := fun ⟨a, ⟨i, hi⟩⟩ ⟨b, ⟨j, hj⟩⟩ ⟨c, ⟨k, hk⟩⟩ ↦ by
      have hpz : ∀ k : ℕ, (θ ^ k) z = z := fun k ↦ by
        induction k with | zero => rfl | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hθz]
      have hpa (p q : ℕ) (g : G) : (θ ^ (p + q)) g = (θ ^ p) ((θ ^ q) g) := by
        rw [pow_add, MulAut.mul_apply]
      have hcm {k : ℕ} (hk : n ≤ k) (g : G) : z * (θ ^ (k - n)) g = (θ ^ k) g * z := by
        conv_rhs => rw [← Nat.sub_add_cancel hk, hpa, hθn, MulAut.conj_apply]
        rw [map_mul, map_mul, map_inv, hpz]; group
      change m (m ⟨a, ⟨i, hi⟩⟩ ⟨b, ⟨j, hj⟩⟩) ⟨c, ⟨k, hk⟩⟩ =
        m ⟨a, ⟨i, hi⟩⟩ (m ⟨b, ⟨j, hj⟩⟩ ⟨c, ⟨k, hk⟩⟩)
      dsimp only [m]
      by_cases hij : i + j < n <;> by_cases hjk : j + k < n <;>
        simp only [hij, hjk, ↓reduceDIte] <;> split <;> split <;> first
        | omega
        | (refine CyclicExt.ext ?_ (Fin.ext (by dsimp only; omega))
           dsimp only; simp only [map_mul, ← hpa, hpz]
           try rw [mul_assoc (a * (θ ^ i) b) z, hcm (by omega)]
           group)
    one_mul := fun ⟨a, ⟨i, hi⟩⟩ ↦ by change m o ⟨a, ⟨i, hi⟩⟩ = _; simp [m, o, hi]
    mul_one := fun ⟨a, ⟨i, hi⟩⟩ ↦ by change m ⟨a, ⟨i, hi⟩⟩ o = _; simp [m, o, hi]
    inv_mul_cancel := fun ⟨a, ⟨i, hi⟩⟩ ↦ by
      change m (iv ⟨a, ⟨i, hi⟩⟩) ⟨a, ⟨i, hi⟩⟩ = o
      by_cases h0 : i = 0
      · subst h0; simp [m, iv, o, hn]
      · simp only [iv, h0, ↓reduceDIte, m, show ¬ (n - i) + i < n by omega, map_inv]
        ext <;> simp [o, mul_assoc]; omega }

theorem mul_def (x y : CyclicExt θ z n hn hθz hθn) : x * y =
    if h : x.snd.val + y.snd.val < n then
      ⟨x.fst * (θ ^ x.snd.val) y.fst, ⟨x.snd.val + y.snd.val, h⟩⟩
    else ⟨x.fst * (θ ^ x.snd.val) y.fst * z, ⟨x.snd.val + y.snd.val - n, by omega⟩⟩ := rfl

theorem inv_def (x : CyclicExt θ z n hn hθz hθn) : x⁻¹ =
    if h : x.snd.val = 0 then ⟨x.fst⁻¹, ⟨0, hn⟩⟩
    else ⟨z⁻¹ * (θ ^ (n - x.snd.val)) x.fst⁻¹, ⟨n - x.snd.val, by omega⟩⟩ := rfl

/-- Inclusion `G →* CyclicExt`. -/
public def inl : G →* CyclicExt θ z n hn hθz hθn where
  toFun g := ⟨g, ⟨0, hn⟩⟩
  map_one' := rfl
  map_mul' a b := by rw [mul_def]; simp [hn]

/-- `CyclicExt.inl` is injective. -/
public theorem inl_injective : Function.Injective (inl (hn := hn) (hθz := hθz) (hθn := hθn)) :=
  fun _ _ h ↦ congrArg CyclicExt.fst h

/-- Quotient projection `CyclicExt →* Multiplicative (ZMod n)`. -/
@[expose] public def toZMod : CyclicExt θ z n hn hθz hθn →* Multiplicative (ZMod n) where
  toFun x := Multiplicative.ofAdd (x.snd.val : ZMod n)
  map_one' := by change Multiplicative.ofAdd ((0 : ℕ) : ZMod n) = 1; simp
  map_mul' x y := by
    change Multiplicative.ofAdd ((x * y).snd.val : ZMod n) = _ * _
    rw [← ofAdd_add, mul_def]; congr 1; split_ifs with h
    · simp
    · rw [Nat.cast_sub (Nat.le_of_not_lt h), Nat.cast_add, ZMod.natCast_self, sub_zero]

/-- Value of `toZMod`. -/
public theorem toZMod_apply (x : CyclicExt θ z n hn hθz hθn) :
    toZMod x = Multiplicative.ofAdd (x.snd.val : ZMod n) := rfl

/-- `toZMod` vanishes on `inl g`. -/
@[simp] public theorem toZMod_inl (g : G) :
    toZMod (inl (hn := hn) (hθz := hθz) (hθn := hθn) g) = 1 := by
  change Multiplicative.ofAdd ((0 : ℕ) : ZMod n) = 1; simp

/-- Kernel of `toZMod` equals the range of `inl`. -/
public theorem mem_range_inl_iff_toZMod_eq_one (x : CyclicExt θ z n hn hθz hθn) :
    x ∈ (inl (hn := hn) (hθz := hθz) (hθn := hθn)).range ↔ toZMod x = 1 := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ toZMod_inl g, fun hx ↦ ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have h0 : x.snd.val = 0 := Nat.eq_zero_of_dvd_of_lt
    ((ZMod.natCast_eq_zero_iff x.snd.val n).mp
      (by simpa [toZMod_apply] using congrArg Multiplicative.toAdd hx))
    x.snd.isLt
  exact ⟨x.fst, CyclicExt.ext rfl (Fin.ext h0.symm)⟩

/-- Generator `(1, 1)` of `CyclicExt` when `1 < n`. -/
public def gen (hn1 : 1 < n) : CyclicExt θ z n hn hθz hθn := ⟨1, ⟨1, hn1⟩⟩

/-- Image of `gen` under `toZMod`. -/
@[simp] public theorem toZMod_gen (hn1 : 1 < n) :
    toZMod (gen (hn := hn) (hθz := hθz) (hθn := hθn) hn1) = Multiplicative.ofAdd (1 : ZMod n) := by
  simp [toZMod, gen]

theorem conj_pow_eq {H K : Type*} [Group H] [Group K] {f : H →* K} {e : K} {ψ : MulAut H}
    (h : ∀ x, e * f x * e⁻¹ = f (ψ x)) : ∀ k x, e ^ k * f x * (e ^ k)⁻¹ = f ((ψ ^ k) x)
  | 0, _ => by simp
  | k + 1, x => by
      rw [pow_succ', mul_inv_rev,
        show e * e ^ k * f x * ((e ^ k)⁻¹ * e⁻¹) = e * (e ^ k * f x * (e ^ k)⁻¹) * e⁻¹ by group,
        conj_pow_eq h k x, h, ← MulAut.mul_apply, ← pow_succ']

theorem gen_mul_inl_mul_gen_inv (hn1 : 1 < n) (g : G) :
    gen (hn := hn) (hθz := hθz) (hθn := hθn) hn1 * inl g * (gen hn1)⁻¹ = inl (θ g) := by
  change (⟨1, ⟨1, hn1⟩⟩ : CyclicExt θ z n hn hθz hθn) * ⟨g, ⟨0, hn⟩⟩ *
    (⟨1, ⟨1, hn1⟩⟩ : CyclicExt θ z n hn hθz hθn)⁻¹ = ⟨θ g, ⟨0, hn⟩⟩
  simp only [mul_def, inv_def, hn1, ↓reduceDIte, show ¬ (1 : ℕ) = 0 by omega,
    show ¬ 1 + (n - 1) < n by omega, pow_one, map_inv]
  refine CyclicExt.ext ?_ (Fin.ext (by dsimp only; omega)); simp [hθz, mul_assoc]

/-- Twisted commutation `gen * inl g = inl (θ g) * gen`. -/
public theorem gen_mul_inl (hn1 : 1 < n) (g : G) :
    gen (hn := hn) (hθz := hθz) (hθn := hθn) hn1 * inl g = inl (θ g) * gen hn1 := by
  rw [← gen_mul_inl_mul_gen_inv hn1 g]; group

theorem gen_pow_of_lt (hn1 : 1 < n) :
    ∀ k : ℕ, (hk : k < n) → (gen (hn := hn) (hθz := hθz) (hθn := hθn) hn1) ^ k = ⟨1, ⟨k, hk⟩⟩
  | 0, _ => rfl
  | k + 1, hk => by
      rw [pow_succ, gen_pow_of_lt hn1 k (Nat.lt_of_succ_lt hk)]
      change (⟨1, ⟨k, _⟩⟩ : CyclicExt θ z n hn hθz hθn) * ⟨1, ⟨1, hn1⟩⟩ = _; simp [mul_def, hk]

theorem gen_pow_n (hn1 : 1 < n) :
    (gen (hn := hn) (hθz := hθz) (hθn := hθn) hn1) ^ n = inl z := by
  rw [show (gen (hn := hn) (hθz := hθz) (hθn := hθn) hn1) ^ n = (gen hn1) ^ (n - 1) * gen hn1 by
      rw [← pow_succ, Nat.sub_add_cancel hn], gen_pow_of_lt hn1 (n - 1) (by omega)]
  change (⟨1, ⟨n - 1, _⟩⟩ : CyclicExt θ z n hn hθz hθn) * ⟨1, ⟨1, hn1⟩⟩ = ⟨z, ⟨0, hn⟩⟩
  simp only [mul_def, show ¬ (n - 1) + 1 < n by omega, ↓reduceDIte, map_one, mul_one, one_mul]
  exact CyclicExt.ext rfl (Fin.ext (by simp; omega))

/-- Left-coset decomposition `x = inl x.fst * gen ^ x.snd`. -/
public theorem eq_inl_mul_gen_pow (hn1 : 1 < n) (x : CyclicExt θ z n hn hθz hθn) :
    x = inl x.fst * (gen hn1) ^ x.snd.val := by
  rw [gen_pow_of_lt hn1 x.snd.val x.snd.isLt]
  change x = (⟨x.fst, ⟨0, hn⟩⟩ : CyclicExt θ z n hn hθz hθn) * ⟨1, x.snd⟩
  simp [mul_def, x.snd.isLt]

/-- Product `inl g * gen ^ k` equals `⟨g, k⟩`. -/
public theorem inl_mul_gen_pow (hn1 : 1 < n) (g : G) (k : Fin n) :
    inl (hn := hn) (hθz := hθz) (hθn := hθn) g * (gen hn1) ^ k.val = ⟨g, k⟩ :=
  (eq_inl_mul_gen_pow hn1 ⟨g, k⟩).symm

/-- Right-coset decomposition `x = gen ^ x.snd * inl ((θ ^ x.snd)⁻¹ x.fst)`. -/
public theorem eq_gen_pow_mul_inl (hn1 : 1 < n) (x : CyclicExt θ z n hn hθz hθn) :
    x = (gen hn1) ^ x.snd.val * inl (((θ ^ x.snd.val)⁻¹) x.fst) := by
  have h2 := conj_pow_eq (gen_mul_inl_mul_gen_inv (hn := hn) (hθz := hθz) (hθn := hθn) hn1)
    x.snd.val (((θ ^ x.snd.val)⁻¹) x.fst)
  rw [MulAut.apply_inv_self] at h2; conv_lhs => rw [eq_inl_mul_gen_pow hn1 x, ← h2]
  group

end CyclicExt
end CyclicExt

section BaumslagAut

open Subgroup QuotientGroup CyclicExt

variable {G : Type*} [Group G]

theorem comm_mul_central {H : Type*} [Group H] {a b u v : H}
    (hu : ∀ x : H, Commute u x) (hv : ∀ x : H, Commute v x) : ⁅a * u, b * v⁆ = ⁅a, b⁆ := by
  simp only [commutatorElement_def, mul_inv_rev]
  calc a * u * (b * v) * (u⁻¹ * a⁻¹) * (v⁻¹ * b⁻¹)
      = a * (u * b) * (v * u⁻¹) * (a⁻¹ * v⁻¹) * b⁻¹ := by group
    _ = a * (b * u) * (u⁻¹ * v) * (v⁻¹ * a⁻¹) * b⁻¹ := by
          rw [(hu b).eq, (hu v).inv_left.symm.eq, (hv a⁻¹).inv_left.symm.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by group

theorem mulAut_eq_one_of_rf (hG : TauCeti.LimitGroup.IsResiduallyFree G)
    {ψ : MulAut G} {m : ℕ} (hm : 0 < m) (hψm : ψ ^ m = 1)
    (hψab : ∀ g : G, g⁻¹ * ψ g ∈ commutator G) : ψ = 1 := by
  obtain ⟨q, hqm, hq⟩ := Nat.exists_infinite_primes (m + 1)
  have hcop : Nat.Coprime m q :=
    (hq.coprime_iff_not_dvd.mpr fun h ↦ Nat.not_lt_of_ge (Nat.le_of_dvd hm h) (by omega)).symm
  have hstep : ∀ k g, g⁻¹ * ψ g ∈ (⊤ : Subgroup G).pLowerCentralSeries q (k + 1) := fun k ↦ by
    induction k with
    | zero => intro g; rw [top_pLowerCentralSeries_one]; exact mem_sup_right (hψab g)
    | succ k ih =>
        set L1 := (⊤ : Subgroup G).pLowerCentralSeries q (k + 1)
        set L2 := (⊤ : Subgroup G).pLowerCentralSeries q (k + 2)
        let π := mk' L2
        have hcent (u : G) (hu : u ∈ L1) (y : G) : Commute (π u) (π y) := by
          rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
          exact (eq_one_iff _).mpr (commutator_mem_pLowerCentralSeries_succ q ⊤ hu trivial)
        have hpowq (u : G) (hu : u ∈ L1) : (π u) ^ q = 1 :=
          mk_pow_eq_one_of_mem_pLowerCentralSeries q ⊤ hu
        have hfix : ∀ u ∈ L1, π (ψ u) = π u := fun u hu ↦
          (pLowerCentralSeries_succ_le_iff.mpr
            ⟨fun x _ ↦ by
                change π (ψ (x ^ q)) = π (x ^ q)
                rw [map_pow, show ψ x = x * (x⁻¹ * ψ x) by group, map_pow, map_mul,
                  (hcent _ (ih x) x).symm.mul_pow, hpowq _ (ih x), mul_one, map_pow],
              fun x _ y _ ↦ by
                change π (ψ ⁅x, y⁆) = π ⁅x, y⁆
                have hπ (t : G) : π (ψ t) = π t * π (t⁻¹ * ψ t) := by
                  rw [← map_mul]; exact congrArg π (by group)
                have hcz (t : G) (z : G ⧸ L2) : Commute (π (t⁻¹ * ψ t)) z :=
                  let ⟨y', hy'⟩ := mk'_surjective L2 z; hy' ▸ hcent _ (ih t) y'
                rw [map_commutatorElement, map_commutatorElement, hπ x, hπ y,
                  comm_mul_central (hcz x) (hcz y), ← map_commutatorElement]⟩ :
            L1 ≤ MonoidHom.eqLocus (π.comp ψ.toMonoidHom) π) hu
        have hfix_pow : ∀ j {u}, u ∈ L1 → π ((ψ ^ j) u) = π u := fun j ↦ by
          induction j with
          | zero => intro _ _; rfl
          | succ j ihj =>
              intro u hu
              have hmem : (ψ ^ j) u ∈ L1 := by
                rw [← characteristic_iff_map_eq.mp (inferInstance : L1.Characteristic)]
                exact ⟨u, hu, rfl⟩
              rw [pow_succ', MulAut.mul_apply, hfix _ hmem, ihj hu]
        intro g; set c := g⁻¹ * ψ g
        have hiter : ∀ j : ℕ, π ((ψ ^ j) g) = π g * (π c) ^ j := fun j ↦ by
          induction j with
          | zero => simp
          | succ j ihj =>
              rw [pow_succ, MulAut.mul_apply, show ψ g = g * c by simp [c], map_mul, map_mul,
                ihj, hfix_pow j (ih g), pow_succ, mul_assoc]
        have hm_eq := hiter m; rw [hψm, MulAut.one_apply] at hm_eq
        have hcm : (π c) ^ m = 1 := by
          simpa [← mul_assoc] using congrArg ((π g)⁻¹ * ·) hm_eq.symm
        exact (eq_one_iff c).mp <| orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
          hcop ▸ Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hcm)
            (orderOf_dvd_iff_pow_eq_one.mpr (hpowq c (ih g)))
  ext g; by_contra hne
  obtain ⟨f, hf⟩ := (TauCeti.LimitGroup.isResiduallyFree_iff_fin_two.mp hG) (g⁻¹ * ψ g)
    fun h ↦ hne (inv_mul_eq_one.mp h).symm
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨M, _, _, hMq, hcM⟩ := FreeGroup.exists_normal_isPGroup_quotient_notMem (p := q) hf
  have : Finite (FreeGroup (Fin 2) ⧸ M) := finite_quotient_of_finiteIndex
  obtain ⟨k, hk⟩ := (hMq.of_injective (⊤ : Subgroup _).subtype
    (subtype_injective _)).exists_pLowerCentralSeries_eq_bot
  have hle : ((⊤ : Subgroup G).pLowerCentralSeries q (k + 1)).map ((mk' M).comp f) ≤
      (⊤ : Subgroup (FreeGroup (Fin 2) ⧸ M)).pLowerCentralSeries q (k + 1) := by
    rw [pLowerCentralSeries_map]; exact pLowerCentralSeries_mono q (k + 1) le_top
  have hmem := hle ⟨g⁻¹ * ψ g, hstep k g, rfl⟩
  rw [le_bot_iff.mp ((pLowerCentralSeries_succ_le q ⊤ k).trans (le_of_eq hk)), mem_bot] at hmem
  exact hcM ((eq_one_iff _).mp hmem)

/-- If `G` is centerless and `φ ^ p = MulAut.conj w`, then `φ w = w`. -/
public theorem apply_eq_self_of_pow_eq_conj (hZ : Subgroup.center G = ⊥) {φ : MulAut G} {w : G}
    {p : ℕ} (hφp : φ ^ p = MulAut.conj w) : φ w = w := by
  have hconj (x : G) : φ w * x * (φ w)⁻¹ = w * x * w⁻¹ := by
    obtain ⟨y, rfl⟩ := φ.surjective x
    have h1 : φ ((φ ^ p) y) = (φ ^ p) (φ y) := by
      rw [← MulAut.mul_apply, ← pow_succ', pow_succ, MulAut.mul_apply]
    simpa [hφp, MulAut.conj_apply] using h1
  have hmem : w⁻¹ * φ w ∈ center G := mem_center_iff.mpr fun x ↦ by
    calc x * (w⁻¹ * φ w) = w⁻¹ * (w * x * w⁻¹) * φ w := by group
      _ = w⁻¹ * (φ w * x * (φ w)⁻¹) * φ w := by rw [← hconj]
      _ = w⁻¹ * φ w * x := by group
  rw [hZ, mem_bot] at hmem; exact (inv_mul_eq_one.mp hmem).symm

/-- Torsion-freeness of `CyclicExt` for a residually free centerless group. -/
public theorem isMulTorsionFree_cyclicExt (hG : TauCeti.LimitGroup.IsResiduallyFree G)
    (hZ : Subgroup.center G = ⊥) {p : ℕ} (hp : p.Prime) {φ : MulAut G} {w : G}
    (hφ_out : φ ∉ MulAut.innerAut G) (hφp : φ ^ p = MulAut.conj w)
    (hφab : ∀ g : G, g⁻¹ * φ g ∈ commutator G) :
    IsMulTorsionFree (CyclicExt φ w p hp.pos (apply_eq_self_of_pow_eq_conj hZ hφp) hφp) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isMulTorsionFree_iff_not_isOfFinOrder]; intro e he1 hfin
  have hinl_tf : ∀ {g : G}, IsOfFinOrder (inl (hn := hp.pos)
      (hθz := apply_eq_self_of_pow_eq_conj hZ hφp) (hθn := hφp) g) → g = 1 := fun {g} hg ↦ by
    by_contra hne; obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    exact isMulTorsionFree_iff_not_isOfFinOrder.mp hG.isMulTorsionFree hne
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, inl_injective (by simpa using hpow)⟩)
  by_cases hzm : toZMod e = 1
  · obtain ⟨g, rfl⟩ := (mem_range_inl_iff_toZMod_eq_one e).mpr hzm
    exact he1 (by rw [hinl_tf hfin, map_one])
  · have hne0 : (e.snd.val : ZMod p) ≠ 0 := fun h0 ↦ hzm (by rw [toZMod_apply, h0]; rfl)
    let e' := e ^ ((e.snd.val : ZMod p)⁻¹).val
    have he'_zmod : toZMod e' = Multiplicative.ofAdd (1 : ZMod p) := by
      simp only [e', map_pow, toZMod_apply]
      rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne0]
    have he'_snd : e'.snd = ⟨1, hp.one_lt⟩ := Fin.ext <| by
      have hv := congrArg (ZMod.val ∘ Multiplicative.toAdd) he'_zmod
      rwa [Function.comp_apply, Function.comp_apply, toZMod_apply, toAdd_ofAdd,
        toAdd_ofAdd, ZMod.val_natCast_of_lt e'.snd.isLt, ZMod.val_one] at hv
    obtain ⟨h, hh⟩ := (mem_range_inl_iff_toZMod_eq_one (e' ^ p)).mpr <| by
      rw [map_pow, he'_zmod, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]; rfl
    have he'p : e' ^ p = 1 := by rw [← hh, hinl_tf (g := h) (hh.symm ▸ hfin.pow.pow), map_one]
    let ψ : MulAut G := MulAut.conj e'.fst * φ
    have hconj1 (x : G) : e' * inl x * e'⁻¹ = inl (ψ x) := by
      have he'eq : e' = inl e'.fst * gen hp.one_lt := by
        simpa [he'_snd] using eq_inl_mul_gen_pow hp.one_lt e'
      rw [he'eq, mul_inv_rev,
        show inl e'.fst * gen hp.one_lt * inl x * ((gen hp.one_lt)⁻¹ * (inl e'.fst)⁻¹) =
          inl e'.fst * (gen hp.one_lt * inl x * (gen hp.one_lt)⁻¹) * (inl e'.fst)⁻¹ by group,
        gen_mul_inl_mul_gen_inv]; simp [ψ, MulAut.conj_apply]
    have hψ1 : ψ = 1 := mulAut_eq_one_of_rf hG hp.pos
      (MulEquiv.ext fun x ↦ inl_injective (by simpa [he'p] using (conj_pow_eq hconj1 p x).symm))
      fun x ↦ by
        rw [show x⁻¹ * ψ x = ⁅x⁻¹, e'.fst⁆ * (e'.fst * (x⁻¹ * φ x) * e'.fst⁻¹) by
          simp only [ψ, MulAut.mul_apply, MulAut.conj_apply, commutatorElement_def, inv_inv]; group]
        exact mul_mem (commutator_mem_commutator (mem_top _) (mem_top _))
          ((inferInstance : (commutator G).Normal).conj_mem _ (hφab x) e'.fst)
    exact hφ_out (MulAut.mem_innerAut_iff.mpr ⟨e'.fst⁻¹, by
      rw [map_inv, ← mul_one (MulAut.conj e'.fst)⁻¹, ← hψ1]; simp [ψ]⟩)

end BaumslagAut

section SurfaceResiduallyFree

open TauCeti.LimitGroup Monoid PushoutI CentralizerExt

/-- `S⁺(g, 1)` is fully residually free (indeed free). -/
public theorem isFullyResiduallyFree_one (g : ℕ) :
    TauCeti.LimitGroup.IsFullyResiduallyFree (Orientable g 1) :=
  isFullyResiduallyFree_of_isFreeGroup.of_injective
    (f := (borderedEquivFreeGroup g 0).toMonoidHom) (borderedEquivFreeGroup g 0).injective

/-- For `g ≥ 1`, `S⁺(g, 1)` has trivial center. -/
public theorem center_eq_bot_of_one {g : ℕ} (hg : 1 ≤ g) :
    Subgroup.center (Orientable g 1) = ⊥ := by
  have : Nontrivial ((Fin g ⊕ Fin g) ⊕ Fin 0) :=
    ⟨⟨.inl (.inl ⟨0, hg⟩), .inl (.inr ⟨0, hg⟩), by simp⟩⟩
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ (borderedEquivFreeGroup g 0).injective ?_
  have hmem : borderedEquivFreeGroup g 0 x ∈ Subgroup.center _ :=
    Subgroup.mem_center_iff.mpr fun y ↦ by
      obtain ⟨y', rfl⟩ := (borderedEquivFreeGroup g 0).surjective y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y']
  rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at hmem; simpa using hmem

def surfComm {H : Type*} [Group H] (x y : H) : H := x⁻¹ * y⁻¹ * x * y

theorem map_surfComm {H K : Type*} [Group H] [Group K] (f : H →* K) (x y : H) :
    f (surfComm x y) = surfComm (f x) (f y) := by simp [surfComm]

abbrev F2 := FreeGroup (Fin 2)

def f2Comm : F2 := surfComm (.of 0) (.of 1)

def heisF2 : F2 →* TauCeti.HeisenbergGroup ℤ :=
  FreeGroup.lift fun i ↦ if i = 0 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

theorem heisF2_f2Comm : heisF2 f2Comm = ⟨0, 0, 1⟩ := by
  rw [f2Comm, map_surfComm, show heisF2 (.of 0) = ⟨1, 0, 0⟩ by simp [heisF2],
    show heisF2 (.of 1) = ⟨0, 1, 0⟩ by simp [heisF2], surfComm]; ext <;> simp

theorem f2Comm_ne_one : f2Comm ≠ 1 := fun h ↦ by
  have hz := congrArg (fun x ↦ (heisF2 x).z) h; rw [heisF2_f2Comm, map_one] at hz; simp at hz

theorem centralizer_f2Comm : Subgroup.centralizer {f2Comm} = Subgroup.zpowers f2Comm := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  obtain ⟨c, hc⟩ := (IsFreeGroup.isCyclic_centralizer f2Comm_ne_one).exists_generator
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hc ⟨f2Comm, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩)
  have hck : (c : F2) ^ k = f2Comm := by simpa using congrArg Subtype.val hk
  have hk_abs : k.natAbs = 1 := by
    let g : F2 := if 0 ≤ k then (c : F2) else (c : F2)⁻¹
    have hgn : g ^ k.natAbs = f2Comm := by
      by_cases hk0 : 0 ≤ k <;> simp only [g, hk0, ↓reduceIte]
      · rw [← zpow_natCast, Int.natAbs_of_nonneg hk0, hck]
      · rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk0),
          neg_neg, hck]
    have hmap := congrArg heisF2 hgn
    rw [map_pow, heisF2_f2Comm, TauCeti.HeisenbergGroup.pow_eq] at hmap
    have hx := congrArg TauCeti.HeisenbergGroup.x hmap
    have hy := congrArg TauCeti.HeisenbergGroup.y hmap
    have hz := congrArg TauCeti.HeisenbergGroup.z hmap
    simp only [nsmul_eq_mul] at hx hy hz
    have hkn : (k.natAbs : ℤ) ≠ 0 := fun h0 ↦ by simp [Int.ofNat_eq_zero.mp h0] at hz
    rw [(mul_eq_zero.mp hx).resolve_left hkn, (mul_eq_zero.mp hy).resolve_left hkn,
      zero_mul, mul_zero, add_zero] at hz
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp ⟨(heisF2 g).z, hz.symm⟩)
  have hc_mem : (c : F2) ∈ Subgroup.zpowers f2Comm := by
    rcases Int.natAbs_eq_iff.mp hk_abs with rfl | rfl
    · exact ⟨1, by simpa using hck.symm⟩
    · rw [Nat.cast_one, zpow_neg_one] at hck
      exact inv_eq_iff_eq_inv.mp hck ▸ inv_mem (Subgroup.mem_zpowers f2Comm)
  intro x hx; obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hc ⟨x, hx⟩)
  exact (by simpa using congrArg Subtype.val hm : (c : F2) ^ m = x) ▸ zpow_mem hc_mem m

def doubleMap : ∀ _ : Bool, Multiplicative ℤ →* F2 := fun _ ↦ zpowersHom F2 f2Comm

theorem doubleMap_injective (i : Bool) : Function.Injective (doubleMap i) := fun x y h ↦ by
  have hd : f2Comm ^ (x.toAdd - y.toAdd) = 1 := by
    rw [zpow_sub, show f2Comm ^ x.toAdd = f2Comm ^ y.toAdd by simpa [doubleMap] using h,
      mul_inv_cancel]
  refine Multiplicative.toAdd.injective (sub_eq_zero.mp (by_contra fun hne ↦ ?_))
  have hpow : f2Comm ^ (x.toAdd - y.toAdd).natAbs = 1 := by
    rcases Int.natAbs_eq (x.toAdd - y.toAdd) with h1 | h1
    · simpa using (h1 ▸ hd : f2Comm ^ ((x.toAdd - y.toAdd).natAbs : ℤ) = 1)
    · simpa using (h1 ▸ hd : f2Comm ^ (-((x.toAdd - y.toAdd).natAbs : ℤ)) = 1)
  exact isMulTorsionFree_iff_not_isOfFinOrder.mp
    isFullyResiduallyFree_of_isFreeGroup.isResiduallyFree.isMulTorsionFree f2Comm_ne_one
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Int.natAbs_pos.mpr hne, hpow⟩)

def orientableTwoZeroEquivPushout : Orientable 2 0 ≃* PushoutI doubleMap :=
  MonoidHom.toMulEquiv
    (Orientable.lift ![PushoutI.of false (.of 0), PushoutI.of true (.of 1)]
      ![PushoutI.of false (.of 1), PushoutI.of true (.of 0)] Fin.elim0 (by
        have hof (b : Bool) : PushoutI.of (φ := doubleMap) b f2Comm =
            base doubleMap (.ofAdd 1) := by
          simpa [doubleMap] using of_apply_eq_base doubleMap b (.ofAdd 1)
        simp only [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, show (Fin.succ (0 : Fin 1)) = (1 : Fin 2) from rfl,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [show (PushoutI.of (φ := doubleMap) false (.of 0))⁻¹ *
              (PushoutI.of false (.of 1))⁻¹ * PushoutI.of false (.of 0) *
              PushoutI.of false (.of 1) = PushoutI.of false f2Comm by simp [f2Comm, surfComm],
          show (PushoutI.of (φ := doubleMap) true (.of 1))⁻¹ *
              (PushoutI.of true (.of 0))⁻¹ * PushoutI.of true (.of 1) *
              PushoutI.of true (.of 0) = (PushoutI.of true f2Comm)⁻¹ by
            simp only [f2Comm, surfComm, map_mul, map_inv]; group,
          hof false, hof true, mul_inv_cancel]))
    (PushoutI.lift
      (fun | false => FreeGroup.lift ![a 2 0 0, b 2 0 0]
           | true => FreeGroup.lift ![b 2 0 1, a 2 0 1])
      (zpowersHom (Orientable 2 0) (surfComm (a 2 0 0) (b 2 0 0))) fun s ↦ by
        have hrel := orientableWord_a_b_peripheral 2 0
        simp only [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, show (Fin.succ (0 : Fin 1)) = (1 : Fin 2) from rfl] at hrel
        have hcm : surfComm (b 2 0 1) (a 2 0 1) = surfComm (a 2 0 0) (b 2 0 0) := by
          rw [show surfComm (b 2 0 1) (a 2 0 1) = (surfComm (a 2 0 1) (b 2 0 1))⁻¹ by
            simp only [surfComm]; group]
          exact (eq_inv_of_mul_eq_one_left hrel).symm
        cases s <;> (apply MonoidHom.ext_mint; simp [doubleMap, f2Comm, map_surfComm, hcm]))
    (Orientable.hom_ext (fun i ↦ by fin_cases i <;> simp)
      (fun i ↦ by fin_cases i <;> simp) fun j ↦ Fin.elim0 j)
    (hom_ext_nonempty fun s ↦ by
      cases s <;> (apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp))

abbrev CExt := CentralizerExt f2Comm 1

def pushoutToCExt : PushoutI doubleMap →* CExt :=
  PushoutI.lift
    (fun | false => CentralizerExt.of
         | true => (MulAut.conj (t (u := f2Comm) (n := 1) 0)).toMonoidHom.comp CentralizerExt.of)
    (zpowersHom CExt (CentralizerExt.of f2Comm)) fun s ↦ by
      cases s <;> apply MonoidHom.ext_mint
      · simp [doubleMap]
      · have hc := commute_of_t (u := f2Comm) (n := 1)
          (Subgroup.mem_centralizer_singleton_iff.mpr rfl) 0
        simp [doubleMap, MulAut.conj_apply, hc.symm.eq, mul_assoc]

def tLet (k : ℤ) : CentralizerExtFactor f2Comm 1 true := (1, Pi.mulSingle 0 (.ofAdd k))

theorem tLet_notMem {k : ℤ} (hk : k ≠ 0) : tLet k ∉ (centralizerExtMap f2Comm 1 true).range := by
  rintro ⟨c, hc⟩
  have h2 := congrFun (congrArg Prod.snd hc) 0
  rw [centralizerExtMap_true] at h2; simp only [tLet, Pi.mulSingle_eq_same] at h2
  exact hk (congrArg Multiplicative.toAdd h2).symm

def expandLetters : List (Σ _ : Bool, F2) → List (Σ b, CentralizerExtFactor f2Comm 1 b)
  | [] => []
  | ⟨false, g⟩ :: L => ⟨false, g⟩ :: expandLetters L
  | ⟨true, y⟩ :: L => ⟨true, tLet 1⟩ :: ⟨false, y⟩ :: ⟨true, tLet (-1)⟩ :: expandLetters L

theorem expandLetters_isChain : ∀ {L}, L.IsChain (fun x y ↦ x.1 ≠ y.1) →
    (expandLetters L).IsChain (fun x y ↦ x.1 ≠ y.1)
  | [], _ => .nil
  | [⟨false, _⟩], _ => List.isChain_singleton _
  | [⟨true, _⟩], _ => by simp [expandLetters]
  | ⟨false, _⟩ :: ⟨b, y⟩ :: L, hc => by
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hc
      have ih := expandLetters_isChain h2; cases b <;> simp_all [expandLetters]
  | ⟨true, _⟩ :: ⟨b, y⟩ :: L, hc => by
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hc
      have ih := expandLetters_isChain h2; cases b <;> simp_all [expandLetters]

theorem expandLetters_prod : ∀ L,
    pushoutToCExt (L.map fun p ↦ PushoutI.of (φ := doubleMap) p.1 p.2).prod =
    ((expandLetters L).map fun p ↦ PushoutI.of (φ := centralizerExtMap f2Comm 1) p.1 p.2).prod
  | [] => by simp [expandLetters]
  | ⟨false, g⟩ :: L => by
      simp only [List.map_cons, List.prod_cons, map_mul, expandLetters_prod L, expandLetters]
      rw [pushoutToCExt, PushoutI.lift_of, CentralizerExt.of_def]
  | ⟨true, g⟩ :: L => by
      simp only [List.map_cons, List.prod_cons, map_mul, expandLetters_prod L, expandLetters]
      have htpos : PushoutI.of (φ := centralizerExtMap f2Comm 1) true (tLet 1) = t 0 :=
        (t_def (u := f2Comm) (n := 1) 0).symm
      have htneg : PushoutI.of (φ := centralizerExtMap f2Comm 1) true (tLet (-1)) =
          (t (u := f2Comm) (n := 1) 0)⁻¹ := eq_inv_of_mul_eq_one_right <| by
        rw [← htpos, ← map_mul,
          show (tLet 1 : CentralizerExtFactor f2Comm 1 true) * tLet (-1) = 1 from
            Prod.ext (mul_one 1) (funext fun i ↦ by
              change (tLet 1).2 i * (tLet (-1)).2 i = 1; fin_cases i; simp [tLet]), map_one]
      rw [show pushoutToCExt (PushoutI.of (φ := doubleMap) true g) =
          t 0 * CentralizerExt.of g * (t 0)⁻¹ by simp [pushoutToCExt, MulAut.conj_apply],
        htpos, htneg, ← CentralizerExt.of_def]; group

theorem pushoutToCExt_injective : Function.Injective pushoutToCExt := by
  classical
  have hred : ∀ {L}, (∀ p ∈ L, p.2 ∉ (doubleMap p.1).range) →
      ∀ p ∈ expandLetters L, p.2 ∉ (centralizerExtMap f2Comm 1 p.1).range := by
    have hmemF (b : Bool) (g : F2) (hg : g ∉ (doubleMap b).range) :
        g ∉ (centralizerExtMap f2Comm 1 false).range := by
      have hrg : (doubleMap b).range = Subgroup.centralizer {f2Comm} := by
        rw [centralizer_f2Comm]; ext x; simp [doubleMap, Subgroup.mem_zpowers_iff]
      rw [hrg] at hg; rintro ⟨c, hc⟩; rw [centralizerExtMap_false] at hc; exact hg (hc ▸ c.2)
    intro L; induction L with
    | nil => simp [expandLetters]
    | cons x L ih =>
        intro hr; have ih' := ih fun q hq ↦ hr q (List.mem_cons_of_mem _ hq)
        rcases x with ⟨_ | _, g⟩ <;> intro p hp <;> simp only [expandLetters, List.mem_cons] at hp
        · rcases hp with rfl | hp'; exacts [hmemF false g (hr _ List.mem_cons_self), ih' p hp']
        · rcases hp with rfl | rfl | rfl | hp'
          exacts [tLet_notMem one_ne_zero, hmemF true g (hr _ List.mem_cons_self),
            tLet_notMem (by omega), ih' p hp']
  rw [injective_iff_map_eq_one]; intro x hx
  obtain ⟨d⟩ := NormalWord.transversal_nonempty doubleMap doubleMap_injective
  let W := NormalWord.equiv (d := d) x
  have hWred : ∀ p ∈ W.toList, p.2 ∉ (doubleMap p.1).range := fun ⟨i, g⟩ hl hg ↦ by
    have h1 := (d.compl i).equiv_fst_eq_self_of_mem_of_one_mem (d.one_mem i) hg
    rw [(d.compl i).equiv_fst_eq_one_of_mem_of_one_mem (one_mem _) (W.normalized i g hl)] at h1
    exact W.ne_one _ hl (congrArg Subtype.val h1).symm
  let wExp : CoprodI.Word (CentralizerExtFactor f2Comm 1) :=
    ⟨expandLetters W.toList, fun p hp h1 ↦ hred hWred p hp (h1 ▸ one_mem _),
      expandLetters_isChain W.chain_ne⟩
  have hWprod : x = base doubleMap W.head *
      (W.toList.map fun p ↦ PushoutI.of (φ := doubleMap) p.1 p.2).prod := by
    have hW : x = W.prod := ((NormalWord.equiv (d := d)).symm_apply_apply x).symm
    rw [hW]; simp [NormalWord.prod, CoprodI.Word.prod, map_list_prod, List.map_map,
      Function.comp_def]
  let bElem : Subgroup.centralizer {f2Comm} :=
    ⟨f2Comm ^ W.head.toAdd, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.zpow_left rfl _)⟩
  have hbase : pushoutToCExt (base doubleMap W.head) =
      base (centralizerExtMap f2Comm 1) bElem := by
    rw [pushoutToCExt, lift_base, ← of_apply_eq_base _ false]
    simp [centralizerExtMap_false, CentralizerExt.of_def, bElem]
  have hwEmpty : wExp = CoprodI.Word.empty :=
    Reduced.eq_empty_of_mem_range (centralizerExtMap_injective f2Comm 1) (hred hWred) ⟨bElem⁻¹, by
      have hEq := congrArg pushoutToCExt hWprod
      rw [hx, map_mul, hbase, expandLetters_prod] at hEq
      rw [map_inv, show ofCoprodI (φ := centralizerExtMap f2Comm 1) wExp.prod =
          ((expandLetters W.toList).map fun p ↦
            PushoutI.of (φ := centralizerExtMap f2Comm 1) p.1 p.2).prod by
        simp [wExp, CoprodI.Word.prod, map_list_prod, List.map_map, Function.comp_def]]
      exact (eq_inv_of_mul_eq_one_right hEq.symm).symm⟩
  have hListNil : W.toList = [] := by
    have h0 : expandLetters W.toList = [] := congrArg CoprodI.Word.toList hwEmpty
    rcases hL : W.toList with _ | ⟨⟨_ | _, _⟩, _⟩ <;> simp [hL, expandLetters] at h0 ⊢
  rw [hListNil, List.map_nil, List.prod_nil, mul_one] at hWprod; rw [hWprod, hbase] at hx
  have hhead : W.head = 1 := doubleMap_injective false (by
    simpa [doubleMap, bElem] using congrArg Subtype.val
      (base_injective (centralizerExtMap_injective f2Comm 1) (hx.trans (map_one _).symm)))
  rw [hWprod, hhead, map_one]

theorem isFullyResiduallyFree_two_zero :
    TauCeti.LimitGroup.IsFullyResiduallyFree (Orientable 2 0) :=
  (isFullyResiduallyFree_centralizerExt isFullyResiduallyFree_of_isFreeGroup
    f2Comm_ne_one).of_injective
    (f := pushoutToCExt.comp orientableTwoZeroEquivPushout.toMonoidHom)
    (pushoutToCExt_injective.comp orientableTwoZeroEquivPushout.injective)

abbrev aS (n : ℕ) := a (n + 1) 0

abbrev bS (n : ℕ) := b (n + 1) 0

abbrev al (n : ℕ) := a (n + 1) 0 (Fin.last n)

abbrev bl (n : ℕ) := b (n + 1) 0 (Fin.last n)

def genS (n : ℕ) : Bool → Fin (n + 1) → Orientable (n + 1) 0 | false => aS n | true => bS n

def hComm (n : ℕ) (k : Fin n) : Orientable (n + 1) 0 := surfComm (aS n k.castSucc) (bS n k.castSucc)

theorem coverHom_injective (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : Orientable (n + 1) 0 →* Orientable 2 0, Function.Injective f := by
  let c2 (k : ℤ) (x : Orientable 2 0) := (a 2 0 1) ^ (-k) * x * (a 2 0 1) ^ k
  have hc2_mul (k : ℤ) (x y : Orientable 2 0) : c2 k (x * y) = c2 k x * c2 k y := by
    have hcan : (a 2 0 1) ^ k * (a 2 0 1) ^ (-k) = 1 := by
      rw [← zpow_add, add_neg_cancel, zpow_zero]
    simp only [c2]
    calc (a 2 0 1) ^ (-k) * (x * y) * (a 2 0 1) ^ k
        = (a 2 0 1) ^ (-k) * x * ((a 2 0 1) ^ k * (a 2 0 1) ^ (-k)) * y * (a 2 0 1) ^ k := by
            rw [hcan]; group
      _ = _ := by group
  have hc2_comm (k : ℤ) (x y : Orientable 2 0) :
      surfComm (c2 k x) (c2 k y) = c2 k (surfComm x y) := by
    simp only [c2, surfComm, mul_inv_rev, zpow_neg, inv_inv]; group
  have hconj_b1 : c2 1 (b 2 0 1) = b 2 0 1 * surfComm (a 2 0 0) (b 2 0 0) := by
    have hrel := orientableWord_a_b_peripheral 2 0
    simp only [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, show (Fin.succ (0 : Fin 1)) = (1 : Fin 2) from rfl] at hrel
    have h2 : (b 2 0 1)⁻¹ * (a 2 0 1)⁻¹ * b 2 0 1 * a 2 0 1 = surfComm (a 2 0 0) (b 2 0 0) :=
      eq_of_mul_inv_eq_one (by
        have hi := congrArg Inv.inv hrel
        simp only [mul_inv_rev, inv_inv, inv_one] at hi; rw [← hi]; simp only [surfComm]; group)
    simp only [c2, zpow_neg_one, zpow_one]; rw [← h2]; group
  have hpow_b1 : ∀ m : ℕ, c2 m (b 2 0 1) =
      b 2 0 1 * (List.ofFn fun k : Fin m ↦ c2 k.val (surfComm (a 2 0 0) (b 2 0 0))).prod := by
    intro m; induction m with
    | zero => simp [c2]
    | succ m ih =>
        rw [List.ofFn_succ', List.prod_concat, ← mul_assoc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih, show c2 (m + 1 : ℕ) (b 2 0 1) = c2 m (c2 1 (b 2 0 1)) by
            simp only [c2, Nat.cast_add, Nat.cast_one, neg_add, zpow_add, zpow_neg_one, zpow_one]
            group, hconj_b1, hc2_mul]
  let cov : Orientable (n + 1) 0 →* Orientable 2 0 := Orientable.lift
    (Fin.snoc (fun k : Fin n ↦ c2 k.val (a 2 0 0)) ((a 2 0 1) ^ n))
    (Fin.snoc (fun k : Fin n ↦ c2 k.val (b 2 0 0)) (b 2 0 1)) Fin.elim0 (by
      simp only [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, List.ofFn_succ',
        List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
      simp only [show ∀ x y : Orientable 2 0, x⁻¹ * y⁻¹ * x * y = surfComm x y from fun _ _ ↦ rfl,
        hc2_comm]
      rw [show (List.ofFn fun k : Fin n ↦ c2 k.val (surfComm (a 2 0 0) (b 2 0 0))).prod =
          (b 2 0 1)⁻¹ * c2 n (b 2 0 1) from eq_inv_mul_of_mul_eq (hpow_b1 n).symm]
      simp only [c2, zpow_neg, zpow_natCast, surfComm]; group)
  have hprod_last : (List.ofFn (hComm n)).prod * surfComm (al n) (bl n) = 1 := by
    have h := orientableWord_a_b_peripheral (n + 1) 0
    rwa [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, List.ofFn_succ',
      List.prod_concat] at h
  let sf : Orientable (n + 1) 0 →* Orientable (n + 1) 0 := Orientable.lift
    (Fin.snoc (fun k : Fin n ↦ if _ : k.val + 1 < n then aS n ⟨k.val + 1, by omega⟩
      else (al n)⁻¹ * aS n ⟨0, by omega⟩ * al n) (al n))
    (Fin.snoc (fun k : Fin n ↦ if _ : k.val + 1 < n then bS n ⟨k.val + 1, by omega⟩
      else (al n)⁻¹ * bS n ⟨0, by omega⟩ * al n) (bl n * hComm n ⟨0, by omega⟩)) Fin.elim0 (by
      simp only [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, List.ofFn_succ',
        List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
      set u0 := hComm n ⟨0, by omega⟩
      have hterm (k : Fin n) : surfComm (if _ : k.val + 1 < n then aS n ⟨k.val + 1, by omega⟩
            else (al n)⁻¹ * aS n ⟨0, by omega⟩ * al n)
          (if _ : k.val + 1 < n then bS n ⟨k.val + 1, by omega⟩
            else (al n)⁻¹ * bS n ⟨0, by omega⟩ * al n) =
          if h : k.val + 1 < n then hComm n ⟨k.val + 1, h⟩ else (al n)⁻¹ * u0 * al n := by
        split_ifs with h; · rfl
        · simp only [u0, hComm, surfComm, Fin.castSucc_mk]; group
      simp only [show ∀ x y : Orientable (n + 1) 0, x⁻¹ * y⁻¹ * x * y = surfComm x y from
        fun _ _ ↦ rfl, hterm]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hlist : (List.ofFn fun k : Fin (m + 1) ↦ if h : k.val + 1 < m + 1 then
            hComm (m + 1) ⟨k.val + 1, h⟩ else (al (m + 1))⁻¹ * u0 * al (m + 1)).prod =
          (List.ofFn fun k : Fin m ↦ hComm (m + 1) k.succ).prod *
            ((al (m + 1))⁻¹ * u0 * al (m + 1)) := by
        rw [List.ofFn_succ', List.prod_concat]
        exact congrArg₂ (· * ·) (congrArg List.prod (congrArg List.ofFn
          (funext fun k ↦ by simp [k.isLt, Fin.succ]))) (by simp)
      have hrel := hprod_last; rw [List.ofFn_succ, List.prod_cons] at hrel
      have htail : (List.ofFn fun k : Fin m ↦ hComm (m + 1) k.succ).prod *
          surfComm (al (m + 1)) (bl (m + 1)) = u0⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa [u0, mul_assoc] using hrel)
      rw [hlist, show (List.ofFn fun k : Fin m ↦ hComm (m + 1) k.succ).prod *
            ((al (m + 1))⁻¹ * u0 * al (m + 1)) * surfComm (al (m + 1)) (bl (m + 1) * u0) =
          ((List.ofFn fun k : Fin m ↦ hComm (m + 1) k.succ).prod *
            surfComm (al (m + 1)) (bl (m + 1))) * u0 by simp only [surfComm]; group,
        htail, inv_mul_cancel])
  have hsf (s : Bool) (k : Fin n) : sf (genS n s k.castSucc) =
      if _ : k.val + 1 < n then genS n s ⟨k.val + 1, by omega⟩
      else (al n)⁻¹ * genS n s ⟨0, by omega⟩ * al n := by cases s <;> simp [genS, sf]
  let sfM (m : ℕ) : Orientable (n + 1) 0 →* Orientable (n + 1) 0 :=
    { toFun := sf^[m]
      map_one' := Function.IsFixedPt.iterate sf.map_one m
      map_mul' := fun x y ↦ by
        induction m with
        | zero => rfl
        | succ m ih => simp only [Function.iterate_succ_apply', ih, map_mul] }
  have hpal (m : ℕ) : sf^[m] (al n) = al n :=
    Function.IsFixedPt.iterate (show sf (al n) = al n by simp [sf]) m
  have hpgen : ∀ (s : Bool) (m : ℕ) (k : Fin n) (hkm : k.val + m < n),
      sf^[m] (genS n s k.castSucc) = genS n s ⟨k.val + m, by omega⟩ := fun s m ↦ by
    induction m with
    | zero => intro k _; exact congrArg (genS n s) (Fin.ext (by simp))
    | succ m ih =>
        intro k hkm; rw [Function.iterate_succ_apply', ih k (by omega)]
        change sf (genS n s (⟨k.val + m, by omega⟩ : Fin n).castSucc) = _
        rw [hsf]; simp only [show k.val + m + 1 < n by omega, ↓reduceDIte]; rfl
  have hpbl : ∀ (m : ℕ) (hm : m ≤ n), sf^[m] (bl n) =
      bl n * (List.ofFn fun k : Fin m ↦ hComm n ⟨k.val, by omega⟩).prod := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm; rw [Function.iterate_succ_apply', ih (by omega), map_mul, map_list_prod,
          List.map_ofFn]
        have hcm (k : Fin m) : sf (hComm n ⟨k.val, by omega⟩) = hComm n ⟨k.val + 1, by omega⟩ := by
          change sf (surfComm (genS n false (⟨k.val, by omega⟩ : Fin n).castSucc)
            (genS n true (⟨k.val, by omega⟩ : Fin n).castSucc)) = _
          rw [map_surfComm, hsf, hsf]; simp only [show k.val + 1 < n by omega, ↓reduceDIte]; rfl
        rw [show sf (bl n) = bl n * hComm n ⟨0, by omega⟩ by simp [sf], mul_assoc,
          List.ofFn_succ, List.prod_cons]
        congr 2; exact congrArg List.prod (congrArg List.ofFn (funext hcm))
  have hsfn : sfM n = (MulAut.conj (al n)⁻¹).toMonoidHom := by
    have hcast (s : Bool) (k : Fin n) :
        sfM n (genS n s k.castSucc) = MulAut.conj (al n)⁻¹ (genS n s k.castSucc) := by
      have h2 : sf (genS n s ⟨k.val + (n - 1 - k.val), by omega⟩) =
          (al n)⁻¹ * genS n s ⟨0, by omega⟩ * al n := by
        rw [show (⟨k.val + (n - 1 - k.val), by omega⟩ : Fin (n + 1)) =
          (⟨n - 1, by omega⟩ : Fin n).castSucc from Fin.ext (by simp; omega)]
        rw [hsf]; simp only [show ¬ (n - 1) + 1 < n by omega, ↓reduceDIte]
      change sf^[n] _ = _
      rw [show sf^[n] (genS n s k.castSucc) =
            sf^[k.val + (1 + (n - 1 - k.val))] (genS n s k.castSucc) from
          congrArg (fun t ↦ sf^[t] _) (by omega),
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
        hpgen s (n - 1 - k.val) k (by omega), h2]
      change sfM k.val _ = _; rw [map_mul, map_mul, map_inv]
      change (sf^[k.val] (al n))⁻¹ * sf^[k.val] (genS n s (⟨0, by omega⟩ : Fin n).castSucc) *
        sf^[k.val] (al n) = _
      rw [hpal k.val, hpgen s k.val ⟨0, by omega⟩ (by simp [k.isLt]),
        show (⟨0 + k.val, by omega⟩ : Fin (n + 1)) = k.castSucc from Fin.ext (by simp)]; simp
    refine Orientable.hom_ext
      (fun i ↦ Fin.lastCases (show sf^[n] (al n) = MulAut.conj (al n)⁻¹ (al n) by
        rw [hpal]; simp) (hcast false) i)
      (fun i ↦ Fin.lastCases ?_ (hcast true) i) fun j ↦ Fin.elim0 j
    change sf^[n] (bl n) = _
    rw [hpbl n le_rfl, show (List.ofFn fun k : Fin n ↦ hComm n ⟨k.val, by omega⟩) =
      List.ofFn (hComm n) from rfl, eq_inv_of_mul_eq_one_left hprod_last]
    simp only [surfComm, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
  have hsfn_ap (x) : sf^[n] x = (al n)⁻¹ * x * al n := by
    have : sf^[n] x = (MulAut.conj (al n)⁻¹) x := DFunLike.congr_fun hsfn x
    simpa [MulAut.conj_apply] using this
  let sa : MulAut (Orientable (n + 1) 0) := MonoidHom.toMulEquiv sf
    ((MulAut.conj (al n)).toMonoidHom.comp (sfM (n - 1)))
    (MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      change al n * sf^[n - 1] (sf x) * (al n)⁻¹ = x
      rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega, hsfn_ap]; group)
    (MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, map_mul, map_inv, show sf (al n) = al n by simp [sf]]
      change al n * sf (sf^[n - 1] x) * (al n)⁻¹ = x
      rw [← Function.iterate_succ_apply' sf (n - 1) x, show (n - 1).succ = n by omega, hsfn_ap]
      group)
  have hsa_pow : ∀ m x, (sa ^ m) x = sf^[m] x := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro x; rw [pow_succ', MulAut.mul_apply, Function.iterate_succ_apply', ih]; rfl
  have hfix : sa (al n)⁻¹ = (al n)⁻¹ := by rw [map_inv]; simp [sa, sf]
  have hsan : sa ^ n = MulAut.conj (al n)⁻¹ := MulEquiv.ext fun x ↦ by rw [hsa_pow, hsfn_ap]; simp
  let E := CyclicExt sa (al n)⁻¹ n (by omega) hfix hsan
  let tE : E := CyclicExt.gen (by omega)
  let Ψ : Orientable 2 0 →* E := Orientable.lift
    ![CyclicExt.inl (aS n ⟨0, by omega⟩), tE⁻¹]
    ![CyclicExt.inl (bS n ⟨0, by omega⟩), CyclicExt.inl (bl n)] Fin.elim0 (by
      simp only [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, show (Fin.succ (0 : Fin 1)) = (1 : Fin 2) from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_inv]
      have hconj : tE * (CyclicExt.inl (bl n) : E)⁻¹ * tE⁻¹ = CyclicExt.inl (sa (bl n)⁻¹) := by
        simpa [map_inv] using CyclicExt.gen_mul_inl_mul_gen_inv (by omega) (bl n)⁻¹
      rw [show (CyclicExt.inl (aS n ⟨0, by omega⟩) : E)⁻¹ *
            (CyclicExt.inl (bS n ⟨0, by omega⟩))⁻¹ *
            CyclicExt.inl (aS n ⟨0, by omega⟩) * CyclicExt.inl (bS n ⟨0, by omega⟩) =
          CyclicExt.inl (hComm n ⟨0, by omega⟩) by simp [hComm, surfComm, Fin.castSucc_mk],
        hconj, map_inv, show sa (bl n) = bl n * hComm n ⟨0, by omega⟩ by simp [sa, sf],
        ← map_mul, ← map_mul,
        show hComm n ⟨0, by omega⟩ * ((bl n * hComm n ⟨0, by omega⟩)⁻¹ * bl n) = 1 by group,
        map_one])
  have hcast (s : Bool) (k : Fin n) :
      Ψ (cov (genS n s k.castSucc)) = CyclicExt.inl (genS n s k.castSucc) := by
    rw [show cov (genS n s k.castSucc) = c2 k.val (if s then b 2 0 0 else a 2 0 0) by
        cases s <;> simp [genS, cov]]
    dsimp only [c2]
    rw [map_mul, map_mul, map_zpow, map_zpow, show Ψ (a 2 0 1) = tE⁻¹ by simp [Ψ],
      show Ψ (if s then b 2 0 0 else a 2 0 0) = CyclicExt.inl (genS n s ⟨0, by omega⟩) by
        cases s <;> simp [Ψ, genS]]
    simp only [zpow_neg, zpow_natCast, inv_pow, inv_inv]
    change tE ^ k.val * CyclicExt.inl (genS n s ⟨0, by omega⟩) * (tE ^ k.val)⁻¹ = _
    rw [CyclicExt.conj_pow_eq (CyclicExt.gen_mul_inl_mul_gen_inv (hn := by omega)
        (hθz := hfix) (hθn := hsan) (by omega)) k.val, hsa_pow]
    change CyclicExt.inl (sf^[k.val] (genS n s (⟨0, by omega⟩ : Fin n).castSucc)) = _
    rw [hpgen s k.val ⟨0, by omega⟩ (by simp [k.isLt])]
    exact congrArg CyclicExt.inl (congrArg (genS n s) (Fin.ext (by simp)))
  have hcomp : Ψ.comp cov = CyclicExt.inl := Orientable.hom_ext
    (fun i ↦ Fin.lastCases (by
        rw [MonoidHom.comp_apply, show cov (a (n + 1) 0 (Fin.last n)) = a 2 0 1 ^ n by simp [cov],
          map_pow, show Ψ (a 2 0 1) = tE⁻¹ by simp [Ψ], inv_pow, CyclicExt.gen_pow_n (by omega),
          ← map_inv, inv_inv])
      (hcast false) i)
    (fun i ↦ Fin.lastCases (by simp [cov, Ψ]) (hcast true) i) fun j ↦ Fin.elim0 j
  exact ⟨cov, Function.Injective.of_comp (f := Ψ)
    (by rw [← MonoidHom.coe_comp, hcomp]; exact CyclicExt.inl_injective)⟩

/-- Every closed orientable surface group `S⁺(g, 0)` of genus `g ≥ 2` is fully residually free. -/
public theorem isFullyResiduallyFree_zero {g : ℕ} (hg : 2 ≤ g) :
    TauCeti.LimitGroup.IsFullyResiduallyFree (Orientable g 0) := by
  by_cases hg2 : g = 2
  · subst hg2; exact isFullyResiduallyFree_two_zero
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    obtain ⟨f, hf⟩ := coverHom_injective n (by omega)
    exact isFullyResiduallyFree_two_zero.of_injective hf

/-- For `g ≥ 2`, `S⁺(g, 0)` has trivial center. -/
public theorem center_eq_bot_of_zero {g : ℕ} (hg : 2 ≤ g) :
    Subgroup.center (Orientable g 0) = ⊥ := by
  refine (isFullyResiduallyFree_zero hg).isCommTransitive.center_eq_bot fun hcomm ↦ ?_
  let α : Fin g → F2 := fun i ↦ if i.val = 0 then .of 0 else if i.val = 1 then .of 1 else 1
  let β : Fin g → F2 := fun i ↦ if i.val = 0 then .of 1 else if i.val = 1 then .of 0 else 1
  let f : Orientable g 0 →* F2 := Orientable.lift α β Fin.elim0 <| by
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
    obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_eq_one (fun x hx ↦ by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; simp [α, β]),
      mul_one]; simp [α, β]; group
  have hc := congrArg f (hcomm.is_comm.comm (a g 0 ⟨0, by omega⟩) (b g 0 ⟨0, by omega⟩))
  rw [map_mul, map_mul, show f (a g 0 ⟨0, by omega⟩) = .of 0 by simp [f, α],
    show f (b g 0 ⟨0, by omega⟩) = .of 1 by simp [f, β]] at hc
  exact f2Comm_ne_one (by rw [f2Comm, surfComm, mul_assoc _ (FreeGroup.of 0), hc]; group)

end SurfaceResiduallyFree
end TauCeti.SurfaceGroup.Orientable
