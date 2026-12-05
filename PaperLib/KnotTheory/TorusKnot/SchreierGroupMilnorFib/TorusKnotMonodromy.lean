module

public import PaperLib.KnotTheory.TorusKnot.Group
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.KnotTheory.Markov.Conway

import PaperLib.GroupTheory.Pushout.Amalgamated
import PaperLib.GroupTheory.Pushout.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.PushoutI.Reduced
import TauCeti.GroupTheory.PushoutI.TrivialBase

/-!
# Torus-Knot Amalgamated Free Products, Schreier Classification, and Milnor Monodromy

This module establishes three foundational results for torus knots $T_{p,q}$:
1. `torusKnotGroup_amalgamCenter_infiniteCyclic`: `PaperLib.KnotTheory.TorusKnotGroup p q` is
   isomorphic to `Monoid.PushoutI (torusKnotAmalgamSpan p q)`, has center `Subgroup.zpowers (x^p)`
   isomorphic to `Multiplicative ℤ` for $p, q \ge 2$, and center quotient
   `Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)`.
2. `schreierTheorem_torusKnot_pQClassification`: every finite-order element of `G ∗ H` is conjugate
   into `G` or `H`, yielding Schreier's classification of `TorusKnotGroup p q` for coprime
   $p, q \ge 2$.
3. `milnorMonodromy_torusKnot_cyclotomicFactor`: the Sebastiani–Thom first homology
   $H_1(F_{p,q}; \mathbb{Z}) \cong \widetilde{H}_0(\mu_p) \otimes_{\mathbb{Z}}
   \widetilde{H}_0(\mu_q)$ with monodromy `torusKnotMilnorMonodromy p q` has rank
   $(p - 1)(q - 1)$, cyclotomic characteristic polynomial
   $\prod_{d \mid pq,\, d \nmid p,\, d \nmid q} \Phi_d(X)$, and matches the Conway polynomial on
   $(2, q)$ torus knots.

All proofs use standard Lean axioms only.
-/

public section

open scoped Polynomial TensorProduct
open Monoid Monoid.PushoutI Monoid.Coprod PaperLib.KnotTheory

namespace PaperLib.KnotTheory.OcneanuConwayTorus

universe u

/-! ## Section 1: Amalgamated Free Product Structure and Center of `TorusKnotGroup p q` -/

/-- The amalgamation span `Bool → Multiplicative ℤ →* Multiplicative ℤ` sending `false` to the
`p`-th power map and `true` to the `q`-th power map. -/
def torusKnotAmalgamSpan (p q : ℕ) : Bool → Multiplicative ℤ →* Multiplicative ℤ
  | false => powMonoidHom p
  | true => powMonoidHom q

@[simp, grind =] theorem torusKnotAmalgamSpan_false (p q : ℕ) :
    torusKnotAmalgamSpan p q false = powMonoidHom p := by rfl

@[simp, grind =] theorem torusKnotAmalgamSpan_true (p q : ℕ) :
    torusKnotAmalgamSpan p q true = powMonoidHom q := by rfl

/-- Both amalgamation maps in `torusKnotAmalgamSpan p q` are injective when `1 ≤ p` and `1 ≤ q`. -/
theorem torusKnotAmalgamSpan_injective {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (b : Bool) :
    Function.Injective (torusKnotAmalgamSpan p q b) := by
  have hpow : ∀ {n : ℕ}, 1 ≤ n → Function.Injective (powMonoidHom (α := Multiplicative ℤ) n) :=
    fun {n} hn x y hxy => Multiplicative.toAdd.injective (mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0)
      (by simpa [powMonoidHom_apply, toAdd_pow, zsmul_eq_mul, nsmul_eq_mul] using
        congrArg Multiplicative.toAdd hxy))
  cases b with | false => exact hpow hp | true => exact hpow hq

private theorem mulInt_hom_ext {G : Type*} [Group G] {f g : Multiplicative ℤ →* G}
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by ext; exact h

private theorem zpowersHom_comp_pow {G : Type*} [Group G] (g : G) (n : ℕ) :
    (zpowersHom G g).comp (powMonoidHom n) = zpowersHom G (g ^ n) :=
  mulInt_hom_ext (by simp [powMonoidHom_apply, zpowersHom_apply])

private def torusKnotToPushout (p q : ℕ) :
    TorusKnotGroup p q →* PushoutI (torusKnotAmalgamSpan p q) :=
  TorusKnotGroup.lift (PushoutI.of (φ := torusKnotAmalgamSpan p q) false (Multiplicative.ofAdd 1))
    (PushoutI.of (φ := torusKnotAmalgamSpan p q) true (Multiplicative.ofAdd 1)) <| by
      rw [← (PushoutI.of (φ := torusKnotAmalgamSpan p q) false).map_pow,
        ← (PushoutI.of (φ := torusKnotAmalgamSpan p q) true).map_pow]
      exact (PushoutI.of_apply_eq_base (φ := torusKnotAmalgamSpan p q) false
        (Multiplicative.ofAdd 1)).trans (PushoutI.of_apply_eq_base
        (φ := torusKnotAmalgamSpan p q) true (Multiplicative.ofAdd 1)).symm

private def pushoutToTorusKnot (p q : ℕ) :
    PushoutI (torusKnotAmalgamSpan p q) →* TorusKnotGroup p q :=
  PushoutI.lift (fun b => match b with
      | false => zpowersHom (TorusKnotGroup p q) (TorusKnotGroup.x p q)
      | true => zpowersHom (TorusKnotGroup p q) (TorusKnotGroup.y p q))
    (zpowersHom (TorusKnotGroup p q) (TorusKnotGroup.x p q ^ p)) fun b => by
      cases b
      · exact zpowersHom_comp_pow (TorusKnotGroup.x p q) p
      · rw [torusKnotAmalgamSpan_true, zpowersHom_comp_pow, TorusKnotGroup.x_pow_eq_y_pow]

/-- The explicit group isomorphism `TorusKnotGroup p q ≃* PushoutI (torusKnotAmalgamSpan p q)`. -/
def torusKnotGroupPushoutEquiv (p q : ℕ) :
    TorusKnotGroup p q ≃* PushoutI (torusKnotAmalgamSpan p q) :=
  { toFun := torusKnotToPushout p q, invFun := pushoutToTorusKnot p q
    left_inv := DFunLike.congr_fun (TorusKnotGroup.hom_ext
      (by simp [torusKnotToPushout, pushoutToTorusKnot, TorusKnotGroup.lift_x, PushoutI.lift_of,
        zpowersHom_apply])
      (by simp [torusKnotToPushout, pushoutToTorusKnot, TorusKnotGroup.lift_y, PushoutI.lift_of,
        zpowersHom_apply]) :
      (pushoutToTorusKnot p q).comp (torusKnotToPushout p q) = MonoidHom.id _)
    right_inv := DFunLike.congr_fun (PushoutI.hom_ext_nonempty fun b => mulInt_hom_ext <| by
      cases b <;> simp [torusKnotToPushout, pushoutToTorusKnot, PushoutI.lift_of, zpowersHom_apply,
        TorusKnotGroup.lift_x, TorusKnotGroup.lift_y] :
      (torusKnotToPushout p q).comp (pushoutToTorusKnot p q) = MonoidHom.id _)
    map_mul' := map_mul (torusKnotToPushout p q) }

@[simp, grind =] theorem torusKnotGroupPushoutEquiv_x (p q : ℕ) :
    torusKnotGroupPushoutEquiv p q (TorusKnotGroup.x p q) =
      PushoutI.of (φ := torusKnotAmalgamSpan p q) false (Multiplicative.ofAdd 1) :=
  TorusKnotGroup.lift_x _ _ _

@[simp, grind =] theorem torusKnotGroupPushoutEquiv_y (p q : ℕ) :
    torusKnotGroupPushoutEquiv p q (TorusKnotGroup.y p q) =
      PushoutI.of (φ := torusKnotAmalgamSpan p q) true (Multiplicative.ofAdd 1) :=
  TorusKnotGroup.lift_y _ _ _

@[simp, grind =] theorem torusKnotGroupPushoutEquiv_x_pow (p q : ℕ) :
    torusKnotGroupPushoutEquiv p q (TorusKnotGroup.x p q ^ p) =
      PushoutI.base (torusKnotAmalgamSpan p q) (Multiplicative.ofAdd 1) := by
  rw [map_pow, torusKnotGroupPushoutEquiv_x,
    ← (PushoutI.of (φ := torusKnotAmalgamSpan p q) false).map_pow]
  exact PushoutI.of_apply_eq_base (φ := torusKnotAmalgamSpan p q) false (Multiplicative.ofAdd 1)

@[simp, grind =] theorem torusKnotGroupPushoutEquiv_symm_base (p q : ℕ) (k : ℤ) :
    (torusKnotGroupPushoutEquiv p q).symm
        (PushoutI.base (torusKnotAmalgamSpan p q) (Multiplicative.ofAdd k)) =
      (TorusKnotGroup.x p q ^ p) ^ k := by
  change pushoutToTorusKnot p q (PushoutI.base _ _) = _
  simp [pushoutToTorusKnot, PushoutI.lift_base, zpowersHom_apply]

private def torusKnotSwapHom (p q : ℕ) : TorusKnotGroup p q →* TorusKnotGroup q p :=
  TorusKnotGroup.lift (TorusKnotGroup.y q p) (TorusKnotGroup.x q p)
    (TorusKnotGroup.x_pow_eq_y_pow q p).symm

private theorem torusKnotSwapHom_comp (p q : ℕ) :
    (torusKnotSwapHom q p).comp (torusKnotSwapHom p q) = MonoidHom.id _ :=
  TorusKnotGroup.hom_ext (by simp [torusKnotSwapHom, TorusKnotGroup.lift_x, TorusKnotGroup.lift_y])
    (by simp [torusKnotSwapHom, TorusKnotGroup.lift_x, TorusKnotGroup.lift_y])

/-- Swapping the two generators gives an isomorphism `TorusKnotGroup p q ≃* TorusKnotGroup q p`. -/
def torusKnotGroupSwapEquiv (p q : ℕ) : TorusKnotGroup p q ≃* TorusKnotGroup q p :=
  { toFun := torusKnotSwapHom p q, invFun := torusKnotSwapHom q p
    left_inv := DFunLike.congr_fun (torusKnotSwapHom_comp p q)
    right_inv := DFunLike.congr_fun (torusKnotSwapHom_comp q p)
    map_mul' := map_mul (torusKnotSwapHom p q) }

@[simp, grind =] theorem torusKnotGroupSwapEquiv_x (p q : ℕ) :
    torusKnotGroupSwapEquiv p q (TorusKnotGroup.x p q) = TorusKnotGroup.y q p :=
  TorusKnotGroup.lift_x _ _ _

@[simp, grind =] theorem torusKnotGroupSwapEquiv_y (p q : ℕ) :
    torusKnotGroupSwapEquiv p q (TorusKnotGroup.y p q) = TorusKnotGroup.x q p :=
  TorusKnotGroup.lift_y _ _ _

private theorem ofAdd_one_notMem_range_pow {n : ℕ} (hn : 2 ≤ n) :
    Multiplicative.ofAdd (1 : ℤ) ∉ (powMonoidHom (α := Multiplicative ℤ) n).range := by
  rintro ⟨x, hx⟩
  have hmul : (n : ℤ) * Multiplicative.toAdd x = 1 := by
    simpa [powMonoidHom_apply, toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hx
  have hle : n ≤ 1 :=
    Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp ⟨Multiplicative.toAdd x, hmul.symm⟩)
  omega

private theorem base_mem_center_torusKnotAmalgam (p q : ℕ) (h : Multiplicative ℤ) :
    PushoutI.base (torusKnotAmalgamSpan p q) h ∈
      Subgroup.center (PushoutI (torusKnotAmalgamSpan p q)) := by
  rw [Subgroup.mem_center_iff]; intro g
  induction g using PushoutI.induction_on with
  | of b y =>
    rw [← PushoutI.of_apply_eq_base (φ := torusKnotAmalgamSpan p q) b h, ← map_mul, ← map_mul,
      mul_comm]
  | base h' => rw [← map_mul, ← map_mul, mul_comm]
  | mul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

private theorem normalWord_notMem_range {ι H : Type*} {G : ι → Type*}
    [Group H] [∀ i, Group (G i)] {φ : ∀ i, H →* G i} {d : NormalWord.Transversal φ}
    (v : NormalWord d) {i : ι} {g : G i} (hmem : ⟨i, g⟩ ∈ v.toList) : g ∉ (φ i).range := by
  intro hrange
  have hpair := (d.compl i).1 (a₁ := (⟨1, (φ i).range.one_mem⟩, ⟨g, v.normalized i g hmem⟩))
    (a₂ := (⟨g, hrange⟩, ⟨1, d.one_mem i⟩)) (by simp)
  exact v.ne_one ⟨i, g⟩ hmem (congrArg (fun t => (t.1 : G i)) hpair).symm

private theorem normalWord_map_fst_of_base_mul_reduced {p q : ℕ}
    {d : NormalWord.Transversal (torusKnotAmalgamSpan p q)}
    {x : PushoutI (torusKnotAmalgamSpan p q)} {h₀ : Multiplicative ℤ}
    {w : CoprodI.Word (fun _ : Bool => Multiplicative ℤ)}
    (hx : x = PushoutI.base (torusKnotAmalgamSpan p q) h₀ * PushoutI.ofCoprodI w.prod)
    (hw : PushoutI.Reduced (torusKnotAmalgamSpan p q) w) :
    (NormalWord.equiv (d := d) x).toList.map Sigma.fst = w.toList.map Sigma.fst := by
  obtain ⟨w', hw'prod, hw'fst⟩ := hw.exists_normalWord_prod_eq d
  have heq : NormalWord.equiv (d := d) x = h₀ • w' := NormalWord.prod_injective <| by
    rw [NormalWord.prod_base_smul, hw'prod, ← hx]
    exact (NormalWord.equiv (d := d)).symm_apply_apply x
  rw [heq, NormalWord.base_smul_def']; exact hw'fst

private theorem list_isChain_dropLast {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → l.dropLast.IsChain R
  | [], _ => by simp
  | [_], _ => by simp
  | [_, _], _ => by simp
  | a :: b :: c :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    exact List.isChain_cons_cons.mpr ⟨hc.1, list_isChain_dropLast hc.2⟩

private theorem list_isChain_append_singleton {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {x : α}, l.IsChain R → (∀ y ∈ l.getLast?, R y x) → (l ++ [x]).IsChain R
  | [], _, _, _ => by simp
  | [a], _, _, h => by simpa [List.isChain_cons_cons] using h a (by simp)
  | a :: b :: t, _, hc, h => by
    rw [List.isChain_cons_cons] at hc
    exact List.isChain_cons_cons.mpr
      ⟨hc.1, list_isChain_append_singleton hc.2 fun y hy => h y (by simpa using hy)⟩

private theorem list_isChain_last_of_append_singleton {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {x y : α}, (l ++ [x]).IsChain R → y ∈ l.getLast? → R y x
  | [], _, _, _, hy => by simp at hy
  | [_], _, _, hc, hy => by simp_all [List.isChain_cons_cons]
  | _ :: b :: t, _, _, hc, hy => by
    simp only [List.cons_append, List.isChain_cons_cons] at hc
    exact list_isChain_last_of_append_singleton (l := b :: t) hc.2 (by simpa using hy)

private theorem ofCoprodI_word_prod {ι H : Type*} {G : ι → Type*}
    [Group H] [∀ i, Group (G i)] {φ : ∀ i, H →* G i} (w : CoprodI.Word G) :
    PushoutI.ofCoprodI (φ := φ) w.prod =
      (w.toList.map (fun l => PushoutI.of (φ := φ) l.1 l.2)).prod := by
  change PushoutI.ofCoprodI (φ := φ) (w.toList.map (fun l => CoprodI.of l.2)).prod = _
  rw [map_list_prod, List.map_map]; rfl

/-- For `2 ≤ p` and `2 ≤ q`, the center of `PushoutI (torusKnotAmalgamSpan p q)` is precisely
the range of the amalgamated base subgroup `PushoutI.base`. -/
theorem torusKnotAmalgam_center_eq_range_base {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Subgroup.center (PushoutI (torusKnotAmalgamSpan p q)) =
      (PushoutI.base (torusKnotAmalgamSpan p q)).range := by
  let φ := torusKnotAmalgamSpan p q
  have hφ := torusKnotAmalgamSpan_injective (p := p) (q := q) (by omega) (by omega)
  apply le_antisymm
  · intro z hz
    let d : NormalWord.Transversal φ := (NormalWord.transversal_nonempty φ hφ).some
    let v : NormalWord d := NormalWord.equiv (d := d) z
    have hv_prod_eq : z = PushoutI.base φ v.head * PushoutI.ofCoprodI v.toWord.prod := by
      rw [← (NormalWord.equiv (d := d)).symm_apply_apply z]; rfl
    by_cases hnil : v.toList = []
    · exact ⟨v.head, by rw [hv_prod_eq]; simp [CoprodI.Word.prod, hnil, φ]⟩
    · exfalso
      let i : Bool := (v.toList.head hnil).1; let b : Bool := !i
      have hbi : b ≠ i := Bool.not_ne_self i
      let g : Multiplicative ℤ := Multiplicative.ofAdd 1
      have hg_notMem : g ∉ (φ b).range := by
        cases b
        · exact ofAdd_one_notMem_range_pow hp
        · exact ofAdd_one_notMem_range_pow hq
      have hg_ne_one : g ≠ 1 := fun h => hg_notMem (h ▸ (φ b).range.one_mem)
      have hv_red : PushoutI.Reduced φ v.toWord := fun _ hl => normalWord_notMem_range v hl
      have hmw : v.toWord.fstIdx ≠ some b := by
        rw [CoprodI.Word.fstIdx_ne_iff]; intro l hl
        rw [List.head?_eq_some_head hnil] at hl; exact Option.some.inj hl.symm ▸ hbi
      let wL : CoprodI.Word (fun _ : Bool => Multiplicative ℤ) :=
        CoprodI.Word.cons g v.toWord hmw hg_ne_one
      have hL_eq : PushoutI.of (φ := φ) b g * z =
          PushoutI.base φ v.head * PushoutI.ofCoprodI wL.prod := by
        rw [hv_prod_eq, ← mul_assoc,
          Subgroup.mem_center_iff.mp (base_mem_center_torusKnotAmalgam p q v.head) _,
          mul_assoc, CoprodI.Word.prod_cons, map_mul, PushoutI.ofCoprodI_of]
      have hL_fst := normalWord_map_fst_of_base_mul_reduced (d := d) hL_eq
        (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hg_notMem) (hv_red l))
      have hcomm := Subgroup.mem_center_iff.mp hz (PushoutI.of (φ := φ) b g)
      let init := v.toList.dropLast; let last := v.toList.getLast hnil
      have hv_split : v.toList = init ++ [last] := (List.dropLast_append_getLast hnil).symm
      have hinit_sub : ∀ l ∈ init, l ∈ v.toList := fun _ hl => List.mem_of_mem_dropLast hl
      have hinit_chain := list_isChain_dropLast v.chain_ne
      have hv_prod_split : PushoutI.ofCoprodI (φ := φ) v.toWord.prod =
          (init.map (fun l => PushoutI.of (φ := φ) l.1 l.2)).prod *
            PushoutI.of (φ := φ) last.1 last.2 := by
        rw [ofCoprodI_word_prod, hv_split, List.map_append, List.prod_append]; simp
      by_cases hlast_eq : last.1 = b
      · have hlast_cast : PushoutI.of (φ := φ) last.1 last.2 * PushoutI.of (φ := φ) b g =
            PushoutI.of (φ := φ) b (last.2 * g) := by rw [hlast_eq, ← map_mul]
        by_cases hrg : last.2 * g ∈ (φ b).range
        · rcases hrg with ⟨h', hh'⟩
          let wR : CoprodI.Word (fun _ : Bool => Multiplicative ℤ) :=
            ⟨init, fun l hl => v.ne_one l (hinit_sub l hl), hinit_chain⟩
          have hR_fst := normalWord_map_fst_of_base_mul_reduced (d := d)
            (x := z * PushoutI.of (φ := φ) b g) (h₀ := v.head * h') (w := wR) (by
              rw [hv_prod_eq, hv_prod_split, mul_assoc, mul_assoc, hlast_cast, ← hh',
                PushoutI.of_apply_eq_base,
                Subgroup.mem_center_iff.mp (base_mem_center_torusKnotAmalgam p q h') _,
                ← mul_assoc, ← map_mul, ofCoprodI_word_prod])
            (fun l hl => hv_red l (hinit_sub l hl))
          rw [← hcomm, hL_fst] at hR_fst
          have hlen := congrArg List.length hR_fst
          simp only [List.length_cons, List.length_map, wR, wL, CoprodI.Word.cons, init,
            List.length_dropLast] at hlen; omega
        · have hrg_ne : last.2 * g ≠ 1 := fun h => hrg (h ▸ (φ b).range.one_mem)
          have hinit_last : ∀ y ∈ init.getLast?, y.1 ≠ b := fun y hy =>
            hlast_eq ▸ list_isChain_last_of_append_singleton
              (R := fun a c => a.1 ≠ c.1) (hv_split ▸ v.chain_ne) hy
          let wR : CoprodI.Word (fun _ : Bool => Multiplicative ℤ) :=
            ⟨init ++ [⟨b, last.2 * g⟩], fun l hl =>
              (List.mem_append.mp hl).elim (fun h => v.ne_one l (hinit_sub l h))
                (fun h => (List.mem_singleton.mp h) ▸ hrg_ne),
              list_isChain_append_singleton hinit_chain hinit_last⟩
          have hR_fst := normalWord_map_fst_of_base_mul_reduced (d := d)
            (x := z * PushoutI.of (φ := φ) b g) (h₀ := v.head) (w := wR)
            (by rw [hv_prod_eq, hv_prod_split, mul_assoc, mul_assoc, hlast_cast,
                  ofCoprodI_word_prod]; simp [wR, φ])
            (fun l hl => (List.mem_append.mp hl).elim (fun h => hv_red l (hinit_sub l h))
              (fun h => (List.mem_singleton.mp h) ▸ hrg))
          rw [← hcomm, hL_fst] at hR_fst
          have hlen := congrArg List.length hR_fst; have hpos := List.length_pos_of_ne_nil hnil
          simp only [List.length_cons, List.length_map, wR, wL, CoprodI.Word.cons, init,
            List.length_append, List.length_nil, List.length_dropLast] at hlen; omega
      · have hv_last : ∀ y ∈ v.toList.getLast?, y.1 ≠ b := fun y hy => by
          rw [List.getLast?_eq_some_getLast hnil] at hy; exact Option.some.inj hy.symm ▸ hlast_eq
        let wR : CoprodI.Word (fun _ : Bool => Multiplicative ℤ) :=
          ⟨v.toList ++ [⟨b, g⟩], fun l hl =>
            (List.mem_append.mp hl).elim (v.ne_one l)
              (fun h => (List.mem_singleton.mp h) ▸ hg_ne_one),
            list_isChain_append_singleton v.chain_ne hv_last⟩
        have hR_fst := normalWord_map_fst_of_base_mul_reduced (d := d)
          (x := z * PushoutI.of (φ := φ) b g) (h₀ := v.head) (w := wR)
          (by rw [hv_prod_eq, mul_assoc, ofCoprodI_word_prod, ofCoprodI_word_prod]; simp [wR, φ])
          (fun l hl => (List.mem_append.mp hl).elim (hv_red l)
            (fun h => (List.mem_singleton.mp h) ▸ hg_notMem))
        rw [← hcomm, hL_fst] at hR_fst
        cases hvlist : v.toList with
        | nil => exact hnil hvlist
        | cons a t =>
          have ha : a.1 = i := by simp only [i, hvlist, List.head_cons]
          simp only [wR, wL, CoprodI.Word.cons, hvlist, List.cons_append, List.map_cons] at hR_fst
          exact hbi ((List.cons.inj hR_fst).1.trans ha)
  · rintro _ ⟨h, rfl⟩; exact base_mem_center_torusKnotAmalgam p q h

private theorem mem_center_map_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    e g ∈ Subgroup.center H ↔ g ∈ Subgroup.center G := by
  simp only [Subgroup.mem_center_iff]
  exact ⟨fun h y => by simpa using congrArg e.symm (h (e y)),
    fun h y => by simpa using congrArg e (h (e.symm y))⟩

/-- For `2 ≤ p` and `2 ≤ q`, `Subgroup.center (TorusKnotGroup p q) = Subgroup.zpowers (x^p)`. -/
theorem torusKnotGroup_center_eq_zpowers {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Subgroup.center (TorusKnotGroup p q) = Subgroup.zpowers (TorusKnotGroup.x p q ^ p) := by
  ext g; constructor
  · intro hg
    have hg' := (mem_center_map_iff (torusKnotGroupPushoutEquiv p q) g).mpr hg
    rw [torusKnotAmalgam_center_eq_range_base hp hq] at hg'; rcases hg' with ⟨h, hh⟩
    induction h using Multiplicative.rec with
    | ofAdd k => exact ⟨k, by simpa using congrArg (torusKnotGroupPushoutEquiv p q).symm hh⟩
  · rintro ⟨k, rfl⟩; exact Subgroup.zpow_mem _ (TorusKnotGroup.x_pow_mem_center p q) k

/-- The center of `TorusKnotGroup p q` (`2 ≤ p`, `2 ≤ q`) is isomorphic to `Multiplicative ℤ`. -/
noncomputable def torusKnotGroupCenterEquiv {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Subgroup.center (TorusKnotGroup p q) ≃* Multiplicative ℤ :=
  let φ := torusKnotAmalgamSpan p q
  have hφ := torusKnotAmalgamSpan_injective (p := p) (q := q) (by omega) (by omega)
  let eCenter : Subgroup.center (TorusKnotGroup p q) ≃* Subgroup.center (PushoutI φ) :=
    { toFun := fun g => ⟨torusKnotGroupPushoutEquiv p q g.1,
        (mem_center_map_iff (torusKnotGroupPushoutEquiv p q) g.1).mpr g.2⟩
      invFun := fun g => ⟨(torusKnotGroupPushoutEquiv p q).symm g.1,
        (mem_center_map_iff (torusKnotGroupPushoutEquiv p q).symm g.1).mpr g.2⟩
      left_inv := fun _ => Subtype.ext (by simp), right_inv := fun _ => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
  let eBase : Multiplicative ℤ ≃* (PushoutI.base φ).range :=
    MulEquiv.ofBijective (PushoutI.base φ).rangeRestrict
      ⟨fun _ _ hab => PushoutI.base_injective hφ (congrArg Subtype.val hab),
        (PushoutI.base φ).rangeRestrict_surjective⟩
  (eCenter.trans (MulEquiv.subgroupCongr (torusKnotAmalgam_center_eq_range_base hp hq))).trans
    eBase.symm

private def mulIntToZMod (n : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod n) :=
  (Int.castAddHom (ZMod n)).toMultiplicative

private theorem mulIntToZMod_comp_pow (n : ℕ) : (mulIntToZMod n).comp (powMonoidHom n) = 1 :=
  mulInt_hom_ext (by simp [mulIntToZMod, powMonoidHom_apply, ← ofAdd_nsmul])

private theorem mulIntToZMod_eq_one_iff {n : ℕ} (x : Multiplicative ℤ) :
    mulIntToZMod n x = 1 ↔ x ∈ (powMonoidHom (α := Multiplicative ℤ) n).range := by
  induction x using Multiplicative.rec with
  | ofAdd k =>
    refine ⟨fun hk => ?_, fun ⟨y, hy⟩ => by
      simpa using (congrArg (mulIntToZMod n) hy).symm.trans
        (DFunLike.congr_fun (mulIntToZMod_comp_pow n) y)⟩
    have h0 : (k : ZMod n) = 0 := by simpa [mulIntToZMod] using congrArg Multiplicative.toAdd hk
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mp h0 with ⟨m, rfl⟩
    exact ⟨Multiplicative.ofAdd m, Multiplicative.toAdd.injective
      (by simp [powMonoidHom_apply, toAdd_pow])⟩

private def torusKnotAmalgamQuotProj (p q : ℕ) :
    PushoutI (torusKnotAmalgamSpan p q) →* Multiplicative (ZMod p) ∗ Multiplicative (ZMod q) :=
  PushoutI.lift (fun b => match b with
      | false => Coprod.inl.comp (mulIntToZMod p) | true => Coprod.inr.comp (mulIntToZMod q)) 1
    (fun b => by cases b <;> simp [MonoidHom.comp_assoc, mulIntToZMod_comp_pow])

private def coprodBoolEquivCoprodI (G H : Type u) [Group G] [Group H] :
    (G ∗ H) ≃* CoprodI (Bool.rec (motive := fun _ => Type u) G H) :=
  let _ : ∀ b : Bool, Group (Bool.rec (motive := fun _ => Type u) G H b) := Group.instGroupBoolRec
  let toF := Coprod.lift (CoprodI.of (M := Bool.rec (motive := fun _ => Type u) G H) (i := false))
    (CoprodI.of (M := Bool.rec (motive := fun _ => Type u) G H) (i := true))
  let invF := CoprodI.lift (M := Bool.rec (motive := fun _ => Type u) G H)
    (fun b => match b with | false => Coprod.inl | true => Coprod.inr)
  { toFun := toF, invFun := invF
    left_inv := fun g => DFunLike.congr_fun
      (Coprod.hom_ext (by ext x; simp [toF, invF]) (by ext x; simp [toF, invF]) :
        invF.comp toF = MonoidHom.id _) g
    right_inv := fun g => DFunLike.congr_fun
      (CoprodI.ext_hom (toF.comp invF) (MonoidHom.id _) fun b => by
        cases b <;> ext x <;> simp [toF, invF]) g
    map_mul' := map_mul toF }

private theorem zmod_intCast_surj (n : ℕ) (z : ZMod n) : ∃ k : ℤ, (k : ZMod n) = z := by
  cases n with | zero => exact ⟨z, Int.cast_id⟩ | succ _ => exact ⟨(z.val : ℤ), by simp⟩

private theorem list_isChain_map_sigma {ι : Type*} {A B : ι → Type*} (f : ∀ i, A i → B i) :
    ∀ {l : List (Σ i, A i)}, l.IsChain (fun a b => a.1 ≠ b.1) →
      (l.map (fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, B i))).IsChain (fun a b => a.1 ≠ b.1)
  | [], _ => by simp
  | [_], _ => by simp
  | _ :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    exact List.isChain_cons_cons.mpr ⟨hc.1, list_isChain_map_sigma f (l := b :: t) hc.2⟩

private theorem word_eq_empty_of_prod_eq_one {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)]
    {w : CoprodI.Word F} (hw : w.prod = 1) : w = CoprodI.Word.empty := by
  classical
  exact ((CoprodI.Word.equiv (M := F)).apply_symm_apply w).symm.trans <|
    (congrArg (CoprodI.Word.equiv (M := F)) (hw.trans CoprodI.Word.prod_empty.symm)).trans <|
      (CoprodI.Word.equiv (M := F)).apply_symm_apply CoprodI.Word.empty

private theorem torusKnotAmalgamQuotProj_surjective (p q : ℕ) :
    Function.Surjective (torusKnotAmalgamQuotProj p q) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Coprod.range_inl_sup_range_inr]
  refine sup_le ?_ ?_ <;> (rintro _ ⟨a, rfl⟩; induction a using Multiplicative.rec with
    | ofAdd z =>
      first
      | (obtain ⟨k, rfl⟩ := zmod_intCast_surj p z
         exact ⟨PushoutI.of (φ := torusKnotAmalgamSpan p q) false (Multiplicative.ofAdd k), by
           simp [torusKnotAmalgamQuotProj, PushoutI.lift_of, mulIntToZMod]⟩)
      | (obtain ⟨k, rfl⟩ := zmod_intCast_surj q z
         exact ⟨PushoutI.of (φ := torusKnotAmalgamSpan p q) true (Multiplicative.ofAdd k), by
           simp [torusKnotAmalgamQuotProj, PushoutI.lift_of, mulIntToZMod]⟩))

private theorem torusKnotAmalgamQuotProj_ker {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (torusKnotAmalgamQuotProj p q).ker = (PushoutI.base (torusKnotAmalgamSpan p q)).range := by
  classical
  let φ := torusKnotAmalgamSpan p q
  let F : Bool → Type := Bool.rec (motive := fun _ => Type)
    (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let _ : ∀ b : Bool, Group (F b) := Group.instGroupBoolRec
  let qMap : ∀ b : Bool, Multiplicative ℤ →* F b := fun b => match b with
    | false => mulIntToZMod p | true => mulIntToZMod q
  let e := coprodBoolEquivCoprodI (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  apply le_antisymm
  · intro z hz; rw [MonoidHom.mem_ker] at hz
    let d := (NormalWord.transversal_nonempty φ (torusKnotAmalgamSpan_injective hp hq)).some
    let v : NormalWord d := NormalWord.equiv (d := d) z
    have hv_eq : z = PushoutI.base φ v.head * PushoutI.ofCoprodI v.toWord.prod := by
      rw [← (NormalWord.equiv (d := d)).symm_apply_apply z]; rfl
    let wF : CoprodI.Word F :=
      ⟨v.toList.map (fun (l : Σ _ : Bool, Multiplicative ℤ) => (⟨l.1, qMap l.1 l.2⟩ : Σ b, F b)),
        fun l hl => by
          rcases List.mem_map.mp hl with ⟨⟨b, g⟩, hmem, rfl⟩
          have hnotMem := normalWord_notMem_range v hmem
          cases b <;> exact fun h1 => hnotMem ((mulIntToZMod_eq_one_iff g).mp h1),
        list_isChain_map_sigma (fun b g => qMap b g) v.chain_ne⟩
    have hwF_prod : wF.prod = 1 := by
      have hmap : e (torusKnotAmalgamQuotProj p q z) = wF.prod := by
        have hbase : torusKnotAmalgamQuotProj p q (PushoutI.base φ v.head) = 1 :=
          PushoutI.lift_base _ 1 _ v.head
        rw [hv_eq, map_mul, map_mul, hbase, map_one, one_mul, ofCoprodI_word_prod, map_list_prod,
          map_list_prod, List.map_map, List.map_map]
        change _ = (wF.toList.map (fun l => CoprodI.of l.2)).prod
        simp only [wF, List.map_map]; congr 1; apply List.map_congr_left; rintro ⟨b, g⟩ _
        cases b <;> simp [e, coprodBoolEquivCoprodI, torusKnotAmalgamQuotProj, PushoutI.lift_of,
          qMap]
      rw [← hmap, hz, map_one]
    have hnil : v.toList = [] := by
      simpa [wF, CoprodI.Word.empty] using
        congrArg CoprodI.Word.toList (word_eq_empty_of_prod_eq_one hwF_prod)
    exact ⟨v.head, by rw [hv_eq]; simp [CoprodI.Word.prod, hnil, φ]⟩
  · rintro _ ⟨h, rfl⟩; simp [MonoidHom.mem_ker, torusKnotAmalgamQuotProj, PushoutI.lift_base]

/-- For `2 ≤ p` and `2 ≤ q`, the center quotient of `TorusKnotGroup p q` is isomorphic to
`Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)`. -/
noncomputable def torusKnotGroupCenterQuotientEquiv {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (TorusKnotGroup p q ⧸ Subgroup.center (TorusKnotGroup p q)) ≃*
      (Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)) :=
  let ψ := (torusKnotAmalgamQuotProj p q).comp (torusKnotGroupPushoutEquiv p q).toMonoidHom
  have hsurj := (torusKnotAmalgamQuotProj_surjective p q).comp
    (torusKnotGroupPushoutEquiv p q).surjective
  have hker : Subgroup.center (TorusKnotGroup p q) = ψ.ker := by
    ext g; simp only [ψ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← MonoidHom.mem_ker, torusKnotAmalgamQuotProj_ker (by omega) (by omega),
      ← torusKnotAmalgam_center_eq_range_base hp hq, mem_center_map_iff]
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- **Amalgamated Free Product Structure and Infinite Cyclic Center of `TorusKnotGroup p q`**:
for `2 ≤ p` and `2 ≤ q`, `TorusKnotGroup p q` is isomorphic to
`Monoid.PushoutI (torusKnotAmalgamSpan p q)` with center `(PushoutI.base _).range`,
`Subgroup.center (TorusKnotGroup p q) = Subgroup.zpowers (x p q ^ p) ≃* Multiplicative ℤ`, and
center quotient isomorphic to `Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)`. -/
theorem torusKnotGroup_amalgamCenter_infiniteCyclic {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Nonempty (TorusKnotGroup p q ≃* PushoutI (torusKnotAmalgamSpan p q)) ∧
    Subgroup.center (PushoutI (torusKnotAmalgamSpan p q)) =
      (PushoutI.base (torusKnotAmalgamSpan p q)).range ∧
    Subgroup.center (TorusKnotGroup p q) = Subgroup.zpowers (TorusKnotGroup.x p q ^ p) ∧
    Nonempty (Subgroup.center (TorusKnotGroup p q) ≃* Multiplicative ℤ) ∧
    Nonempty ((TorusKnotGroup p q ⧸ Subgroup.center (TorusKnotGroup p q)) ≃*
      (Multiplicative (ZMod p) ∗ Multiplicative (ZMod q))) :=
  ⟨⟨torusKnotGroupPushoutEquiv p q⟩, torusKnotAmalgam_center_eq_range_base hp hq,
    torusKnotGroup_center_eq_zpowers hp hq, ⟨torusKnotGroupCenterEquiv hp hq⟩,
    ⟨torusKnotGroupCenterQuotientEquiv hp hq⟩⟩

/-! ## Section 2: Free-Product Torsion Classification and Schreier's Theorem -/

private def neWordPow {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (u : CoprodI.NeWord G i j) (hji : j ≠ i) : ℕ → CoprodI.NeWord G i j
  | 0 => u
  | n + 1 => CoprodI.NeWord.append u hji (neWordPow u hji n)

private theorem neWordPow_prod {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (u : CoprodI.NeWord G i j) (hji : j ≠ i) (n : ℕ) :
    (neWordPow u hji n).prod = u.prod ^ (n + 1) := by
  induction n with
  | zero => simp [neWordPow]
  | succ n ih => rw [neWordPow, CoprodI.NeWord.append_prod, ih, ← pow_succ']

private theorem neWord_prod_ne_one {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (u : CoprodI.NeWord G i j) : u.prod ≠ 1 := fun h1 =>
  u.toList_ne_nil (congrArg CoprodI.Word.toList (word_eq_empty_of_prod_eq_one h1))

private theorem isOfFinOrder_of_isConj {G : Type*} [Group G] {x y : G}
    (hconj : IsConj y x) (hx : IsOfFinOrder x) : IsOfFinOrder y := by
  rcases isConj_iff.mp hconj with ⟨c, rfl⟩
  rcases isOfFinOrder_iff_pow_eq_one.mp hx with ⟨n, hn, hpow⟩
  have hc : c * y ^ n * c⁻¹ = 1 := (conj_pow (a := c) (b := y) (i := n)).symm.trans hpow
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
    calc y ^ n = c⁻¹ * (c * y ^ n * c⁻¹) * c := by group
      _ = 1 := by rw [hc]; group⟩

private theorem coprodI_isOfFinOrder_isConj_of {ι : Type*} [Nonempty ι] {F : ι → Type*}
    [∀ i, Group (F i)] {x : CoprodI F} (hx : IsOfFinOrder x) :
    ∃ (i : ι) (a : F i), IsConj (CoprodI.of a) x := by
  classical
  let len : CoprodI F → ℕ := fun y => (CoprodI.Word.equiv (M := F) y).toList.length
  have hex : ∃ n : ℕ, ∃ y : CoprodI F, IsConj y x ∧ len y = n := ⟨len x, x, IsConj.refl x, rfl⟩
  obtain ⟨y, hyconj, hylen⟩ := Nat.find_spec hex
  have hmin : ∀ y' : CoprodI F, IsConj y' x → Nat.find hex ≤ len y' := fun y' hy' =>
    Nat.find_min' hex ⟨y', hy', rfl⟩
  have hyfin := isOfFinOrder_of_isConj hyconj hx
  let w := CoprodI.Word.equiv (M := F) y
  have hwprod : w.prod = y := (CoprodI.Word.equiv (M := F)).symm_apply_apply y
  cases hlist : w.toList with
  | nil =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, 1, by simpa [show y = 1 by rw [← hwprod]; simp [CoprodI.Word.prod, hlist]] using
      hyconj⟩
  | cons a t =>
    cases t with
    | nil => exact ⟨a.1, a.2, by
      simpa [show y = CoprodI.of a.2 by rw [← hwprod]; simp [CoprodI.Word.prod, hlist]] using
        hyconj⟩
    | cons b t' =>
      have hne : w.toList ≠ [] := by rw [hlist]; simp
      let init := w.toList.dropLast; let last := w.toList.getLast hne
      have hw_split : w.toList = init ++ [last] := (List.dropLast_append_getLast hne).symm
      by_cases hij : a.1 = last.1
      · exfalso
        let mid := (b :: t').dropLast
        have hinit_cons : init = a :: mid := by simp [init, mid, hlist]
        have hw_mid : w.toList = a :: (mid ++ [last]) := by
          rw [hw_split, hinit_cons, List.cons_append]
        have hy_decomp : y = CoprodI.of a.2 *
            (mid.map (fun l => CoprodI.of l.2)).prod * CoprodI.of last.2 := by
          rw [← hwprod]; change (w.toList.map (fun l => CoprodI.of l.2)).prod = _
          rw [hw_mid]; simp [mul_assoc]
        let y' : CoprodI F := CoprodI.of last.2 * y * (CoprodI.of last.2)⁻¹
        have hy'_conj : IsConj y' x :=
          (isConj_iff.mpr ⟨(CoprodI.of last.2)⁻¹, by simp [y', mul_assoc]⟩).trans hyconj
        have hba_eq : CoprodI.of last.2 * CoprodI.of a.2 =
            CoprodI.of (M := F) (i := a.1) ((hij.symm ▸ last.2) * a.2) := by
          rcases a with ⟨i, ga⟩; rcases last with ⟨j, gb⟩; dsimp at hij ⊢; subst hij; rw [← map_mul]
        have hy'_eq : y' = CoprodI.of (M := F) (i := a.1) ((hij.symm ▸ last.2) * a.2) *
            (mid.map (fun l => CoprodI.of l.2)).prod := by
          rw [← hba_eq]; simp only [y', hy_decomp]; group
        have hinit_chain : (a :: mid).IsChain (fun l l' => l.1 ≠ l'.1) :=
          hinit_cons ▸ list_isChain_dropLast w.chain_ne
        have hmid_chain : mid.IsChain (fun l l' => l.1 ≠ l'.1) := by
          cases hmid : mid with
          | nil => simp
          | cons c u => rw [hmid, List.isChain_cons_cons] at hinit_chain; exact hinit_chain.2
        have hmid_ne_one : ∀ l ∈ mid, l.2 ≠ 1 := fun l hl => w.ne_one l (by rw [hw_mid]; simp [hl])
        have hlen_w : Nat.find hex = mid.length + 2 := by rw [← hylen]; simp [len, w, hw_mid]
        have hlen_word : ∀ w' : CoprodI.Word F, w'.prod = y' → len y' = w'.toList.length :=
          fun w' h => by
            rw [← h]
            exact congrArg (fun u : CoprodI.Word F => u.toList.length)
              ((CoprodI.Word.equiv (M := F)).apply_symm_apply w')
        by_cases hprod1 : (hij.symm ▸ last.2) * a.2 = 1
        · let w' : CoprodI.Word F := ⟨mid, hmid_ne_one, hmid_chain⟩
          have := hlen_word w' (by rw [hy'_eq, hprod1, map_one, one_mul]; rfl)
          have := hmin y' hy'_conj; simp only [w'] at *; omega
        · let w' : CoprodI.Word F :=
            ⟨⟨a.1, (hij.symm ▸ last.2) * a.2⟩ :: mid,
              fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hprod1) (hmid_ne_one l), by
                cases hmid_eq : mid with
                | nil => simp
                | cons c u =>
                  rw [hmid_eq, List.isChain_cons_cons] at hinit_chain
                  simpa [List.isChain_cons_cons] using hinit_chain⟩
          have := hlen_word w' (by rw [hy'_eq]; simp [w', CoprodI.Word.prod])
          have := hmin y' hy'_conj; simp only [w', List.length_cons] at *; omega
      · exfalso
        obtain ⟨i, j, u, hu⟩ := CoprodI.NeWord.of_word w fun h =>
          List.cons_ne_nil _ _ (hlist ▸ congrArg CoprodI.Word.toList h)
        have hulist : u.toList = w.toList := congrArg CoprodI.Word.toList hu
        have hi : i = a.1 := by
          have h1 := u.toList_head?; rw [hulist, hlist] at h1
          exact (congrArg Sigma.fst (Option.some.inj h1)).symm
        have hj : j = last.1 := by
          have h1 := u.toList_getLast?; rw [hulist, List.getLast?_eq_some_getLast hne] at h1
          exact (congrArg Sigma.fst (Option.some.inj h1)).symm
        have hji : j ≠ i := fun h => hij (hi.symm.trans (h.symm.trans hj))
        have huprod : u.prod = y := by change u.toWord.prod = y; rw [hu, hwprod]
        rcases isOfFinOrder_iff_pow_eq_one.mp hyfin with ⟨k, hkpos, hkpow⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        exact neWord_prod_ne_one (neWordPow u hji m) (by rw [neWordPow_prod, huprod, hkpow])

/-- **Free-Product Torsion Classification**: every finite-order element of a binary free product
`G ∗ H` is conjugate to an element of `G` or an element of `H`. -/
theorem freeProd_isOfFinOrder_isConj_inl_or_inr {G H : Type u} [Group G] [Group H]
    {w : G ∗ H} (hw : IsOfFinOrder w) :
    (∃ a : G, IsConj (Coprod.inl a) w) ∨ (∃ b : H, IsConj (Coprod.inr b) w) := by
  let _ : ∀ b : Bool, Group (Bool.rec (motive := fun _ => Type u) G H b) := Group.instGroupBoolRec
  let e := coprodBoolEquivCoprodI G H
  have hew : IsOfFinOrder (e w) := by
    rcases isOfFinOrder_iff_pow_eq_one.mp hw with ⟨n, hn, hpow⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  obtain ⟨b, a, hconj⟩ := coprodI_isOfFinOrder_isConj_of hew
  have hconj_back : IsConj (e.symm (CoprodI.of a)) w := by
    rcases isConj_iff.mp hconj with ⟨c, hc⟩
    exact isConj_iff.mpr ⟨e.symm c, by simpa [map_mul, map_inv] using congrArg e.symm hc⟩
  cases b with
  | false => exact Or.inl ⟨a, by simpa [e, coprodBoolEquivCoprodI] using hconj_back⟩
  | true => exact Or.inr ⟨a, by simpa [e, coprodBoolEquivCoprodI] using hconj_back⟩

private theorem orderOf_eq_of_isConj {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    orderOf x = orderOf y := by
  rcases isConj_iff.mp h with ⟨c, rfl⟩; exact ((MulAut.conj c).orderOf_eq x).symm

/-- Every finite-order element of `Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)` has order
dividing `p` or dividing `q`. -/
theorem freeProd_zmod_orderOf_dvd {p q : ℕ}
    {w : Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)} (hw : IsOfFinOrder w) :
    orderOf w ∣ p ∨ orderOf w ∣ q := by
  have hdvd : ∀ (n : ℕ) (a : Multiplicative (ZMod n)), orderOf a ∣ n := fun n a =>
    orderOf_dvd_of_pow_eq_one (by
      induction a using Multiplicative.rec with
      | ofAdd _ => exact Multiplicative.toAdd.injective (by simp [toAdd_pow]))
  rcases freeProd_isOfFinOrder_isConj_inl_or_inr hw with ⟨a, ha⟩ | ⟨b, hb⟩
  · left; rw [← orderOf_eq_of_isConj ha, orderOf_injective
      (Coprod.inl (M := Multiplicative (ZMod p)) (N := Multiplicative (ZMod q)))
      Coprod.inl_injective]; exact hdvd p a
  · right; rw [← orderOf_eq_of_isConj hb, orderOf_injective
      (Coprod.inr (M := Multiplicative (ZMod p)) (N := Multiplicative (ZMod q)))
      Coprod.inr_injective]; exact hdvd q b

/-- The generator `inl (ofAdd 1)` of `Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)` has exact
order `p`. -/
theorem freeProd_zmod_orderOf_inl_one (p q : ℕ) :
    orderOf (Coprod.inl (Multiplicative.ofAdd (1 : ZMod p)) :
      Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)) = p := by
  rw [orderOf_injective (Coprod.inl (M := Multiplicative (ZMod p)) (N := Multiplicative (ZMod q)))
    Coprod.inl_injective]; simp [ZMod.addOrderOf_one]

/-- The generator `inr (ofAdd 1)` of `Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)` has exact
order `q`. -/
theorem freeProd_zmod_orderOf_inr_one (p q : ℕ) :
    orderOf (Coprod.inr (Multiplicative.ofAdd (1 : ZMod q)) :
      Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)) = q := by
  rw [orderOf_injective (Coprod.inr (M := Multiplicative (ZMod p)) (N := Multiplicative (ZMod q)))
    Coprod.inr_injective]; simp [ZMod.addOrderOf_one]

private theorem coprime_pair_eq_of_dvd {p q p' q' : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hp' : 2 ≤ p') (hq' : 2 ≤ q')
    (hcop : Nat.Coprime p q) (hcop' : Nat.Coprime p' q')
    (h1 : p ∣ p' ∨ p ∣ q') (h2 : q ∣ p' ∨ q ∣ q')
    (h3 : p' ∣ p ∨ p' ∣ q) (h4 : q' ∣ p ∨ q' ∣ q) :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have hnot : ∀ {a b : ℕ}, 2 ≤ a → Nat.Coprime a b → ¬ a ∣ b := fun ha hc hd => by
    have := Nat.le_of_dvd (by decide) (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd); omega
  rcases h1 with hpp' | hpq'
  · have heq := Nat.dvd_antisymm hpp' (h3.resolve_right fun h => hnot hp hcop (dvd_trans hpp' h))
    exact Or.inl ⟨heq, Nat.dvd_antisymm (h2.resolve_left fun h => hnot hq hcop.symm (heq ▸ h))
      (h4.resolve_left fun h => hnot hq' hcop'.symm (heq.symm ▸ h))⟩
  · have heq := Nat.dvd_antisymm hpq' (h4.resolve_right fun h => hnot hp hcop (dvd_trans hpq' h))
    exact Or.inr ⟨heq, Nat.dvd_antisymm (h2.resolve_right fun h => hnot hq hcop.symm (heq ▸ h))
      (h3.resolve_left fun h => hnot hp' hcop' (heq.symm ▸ h))⟩

private theorem dvd_pair_of_mulEquiv_zmod {a b c d : ℕ}
    (φ : (Multiplicative (ZMod a) ∗ Multiplicative (ZMod b)) ≃*
      (Multiplicative (ZMod c) ∗ Multiplicative (ZMod d)))
    (ha : 2 ≤ a) (hb : 2 ≤ b) : (a ∣ c ∨ a ∣ d) ∧ (b ∣ c ∨ b ∣ d) := by
  refine ⟨?_, ?_⟩
  · have hord : orderOf (φ (Coprod.inl (Multiplicative.ofAdd (1 : ZMod a)))) = a := by
      rw [φ.orderOf_eq, freeProd_zmod_orderOf_inl_one]
    have hd := freeProd_zmod_orderOf_dvd (orderOf_pos_iff.mp (by rw [hord]; omega))
    rwa [hord] at hd
  · have hord : orderOf (φ (Coprod.inr (Multiplicative.ofAdd (1 : ZMod b)))) = b := by
      rw [φ.orderOf_eq, freeProd_zmod_orderOf_inr_one]
    have hd := freeProd_zmod_orderOf_dvd (orderOf_pos_iff.mp (by rw [hord]; omega))
    rwa [hord] at hd

/-- **Schreier's Classification Theorem for Torus Knot Groups**:
for coprime pairs `(p, q)` and `(p', q')` with `p, q, p', q' ≥ 2`, the torus knot groups
`TorusKnotGroup p q` and `TorusKnotGroup p' q'` are isomorphic if and only if
`(p, q) = (p', q')` or `(p, q) = (q', p')`. -/
theorem schreierTheorem_torusKnot_pQClassification {p q p' q' : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hp' : 2 ≤ p') (hq' : 2 ≤ q')
    (hcop : Nat.Coprime p q) (hcop' : Nat.Coprime p' q') :
    Nonempty (TorusKnotGroup p q ≃* TorusKnotGroup p' q') ↔
      (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  constructor
  · rintro ⟨e⟩
    have hmap_center : Subgroup.map e.toMonoidHom (Subgroup.center (TorusKnotGroup p q)) =
        Subgroup.center (TorusKnotGroup p' q') := by
      ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (mem_center_map_iff e x).mpr hx,
        fun hy => ⟨e.symm y, (mem_center_map_iff e.symm y).mpr hy, by simp⟩⟩
    let φ := ((torusKnotGroupCenterQuotientEquiv hp hq).symm.trans
      (QuotientGroup.congr _ _ e hmap_center)).trans (torusKnotGroupCenterQuotientEquiv hp' hq')
    obtain ⟨h1, h2⟩ := dvd_pair_of_mulEquiv_zmod φ hp hq
    obtain ⟨h3, h4⟩ := dvd_pair_of_mulEquiv_zmod φ.symm hp' hq'
    exact coprime_pair_eq_of_dvd hp hq hp' hq' hcop hcop' h1 h2 h3 h4
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨MulEquiv.refl _⟩
    · exact ⟨torusKnotGroupSwapEquiv p q⟩

/-! ## Section 3: Milnor Fiber First Homology, Monodromy, and Cyclotomic Factorization -/

/-- The reduced 0-th homology `H̃₀(μ_m; ℤ) = ker (v ↦ ∑ i : ZMod m, v i)` of the `m`-th roots of
unity. -/
@[ext]
structure TorusKnotReducedRootsHomology (m : ℕ) [NeZero m] where
  /-- Underlying integer-valued function on `ZMod m`. -/
  val : ZMod m → ℤ
  /-- Zero-sum (reduced 0-th homology augmentation) condition. -/
  sum_eq_zero : ∑ i : ZMod m, val i = 0

instance instAddCommGroupTorusKnotReducedRootsHomology (m : ℕ) [NeZero m] :
    AddCommGroup (TorusKnotReducedRootsHomology m) :=
  let _ : Zero (TorusKnotReducedRootsHomology m) := ⟨⟨0, by simp⟩⟩
  let _ : Add (TorusKnotReducedRootsHomology m) :=
    ⟨fun u v => ⟨u.val + v.val, by simp [Finset.sum_add_distrib, u.2, v.2]⟩⟩
  let _ : Neg (TorusKnotReducedRootsHomology m) :=
    ⟨fun u => ⟨-u.val, by simp [Finset.sum_neg_distrib, u.2]⟩⟩
  let _ : Sub (TorusKnotReducedRootsHomology m) :=
    ⟨fun u v => ⟨u.val - v.val, by simp [Finset.sum_sub_distrib, u.2, v.2]⟩⟩
  let _ : SMul ℕ (TorusKnotReducedRootsHomology m) :=
    ⟨fun n u => ⟨n • u.val, by simp [← Finset.mul_sum, u.2]⟩⟩
  let _ : SMul ℤ (TorusKnotReducedRootsHomology m) :=
    ⟨fun n u => ⟨n • u.val, by simp [← Finset.mul_sum, u.2]⟩⟩
  Function.Injective.addCommGroup TorusKnotReducedRootsHomology.val
    (fun _ _ h => TorusKnotReducedRootsHomology.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private def reducedRootsSubmoduleR (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    Submodule R (ZMod m → R) :=
  LinearMap.ker (Fintype.linearCombination R (fun _ : ZMod m => (1 : R)))

private theorem mem_reducedRootsSubmoduleR {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (v : ZMod m → R) : v ∈ reducedRootsSubmoduleR R m ↔ ∑ i : ZMod m, v i = 0 := by
  simp [reducedRootsSubmoduleR, Fintype.linearCombination_apply]

private def reducedRootsLinearEquivSubmodule (m : ℕ) [NeZero m] :
    TorusKnotReducedRootsHomology m ≃ₗ[ℤ] ↥(reducedRootsSubmoduleR ℤ m) :=
  { toFun := fun u => ⟨u.val, (mem_reducedRootsSubmoduleR m u.val).mpr u.sum_eq_zero⟩
    invFun := fun v => ⟨v.1, (mem_reducedRootsSubmoduleR m v.1).mp v.2⟩
    map_add' := fun _ _ => Subtype.ext rfl, map_smul' := fun _ _ => Subtype.ext rfl
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private def reducedRootsCoordEquivR (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    reducedRootsSubmoduleR R m ≃ₗ[R] ({i : ZMod m // i ≠ 0} → R) :=
  { toFun := fun v i => v.1 i.1
    invFun := fun c => ⟨fun i => if h : i = 0 then -∑ j : {j : ZMod m // j ≠ 0}, c j else c ⟨i, h⟩,
      by
        rw [mem_reducedRootsSubmoduleR, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod m))]
        simp only [↓reduceDIte]
        have hsum : ∑ i ∈ Finset.univ.erase (0 : ZMod m),
            (if h : i = 0 then -∑ j : {j : ZMod m // j ≠ 0}, c j else c ⟨i, h⟩) =
            ∑ j : {j : ZMod m // j ≠ 0}, c j := by
          rw [← Finset.sum_attach (Finset.univ.erase (0 : ZMod m))]
          exact Finset.sum_nbij' (fun x => ⟨x.1, Finset.ne_of_mem_erase x.2⟩)
            (fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_attach _ _)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun x _ => by simp [Finset.ne_of_mem_erase x.2])
        rw [hsum, neg_add_cancel]⟩
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    left_inv := fun v => Subtype.ext <| funext fun i => by
      by_cases hi : i = 0
      · subst hi
        have hv0 : v.1 0 + ∑ j ∈ Finset.univ.erase (0 : ZMod m), v.1 j = 0 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod m))]
          exact (mem_reducedRootsSubmoduleR m v.1).mp v.2
        have hsum : ∑ j : {j : ZMod m // j ≠ 0}, v.1 j.1 =
            ∑ j ∈ Finset.univ.erase (0 : ZMod m), v.1 j :=
          (Finset.sum_subtype (Finset.univ.erase (0 : ZMod m)) (fun _ => by simp) v.1).symm
        simp only [↓reduceDIte, hsum]; exact (eq_neg_of_add_eq_zero_left hv0).symm
      · simp [hi]
    right_inv := fun c => funext fun j => by simp [j.2] }

/-- Coordinate linear equivalence `H̃₀(μ_m; ℤ) ≃ₗ[ℤ] ({i : ZMod m // i ≠ 0} → ℤ)`. -/
def torusKnotReducedRootsCoordEquiv (m : ℕ) [NeZero m] :
    TorusKnotReducedRootsHomology m ≃ₗ[ℤ] ({i : ZMod m // i ≠ 0} → ℤ) :=
  (reducedRootsLinearEquivSubmodule m).trans (reducedRootsCoordEquivR ℤ m)

instance instModuleFreeTorusKnotReducedRootsHomology (m : ℕ) [NeZero m] :
    Module.Free ℤ (TorusKnotReducedRootsHomology m) :=
  Module.Free.of_equiv (torusKnotReducedRootsCoordEquiv m).symm

instance instModuleFiniteTorusKnotReducedRootsHomology (m : ℕ) [NeZero m] :
    Module.Finite ℤ (TorusKnotReducedRootsHomology m) :=
  Module.Finite.equiv (torusKnotReducedRootsCoordEquiv m).symm

private def shiftMapR (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    reducedRootsSubmoduleR R m ≃ₗ[R] reducedRootsSubmoduleR R m :=
  { toFun := fun v => ⟨fun i => v.1 (i + 1), (mem_reducedRootsSubmoduleR m _).mpr <|
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) v.1).trans
        ((mem_reducedRootsSubmoduleR m v.1).mp v.2)⟩
    invFun := fun v => ⟨fun i => v.1 (i - 1), (mem_reducedRootsSubmoduleR m _).mpr <|
      (Equiv.sum_comp (Equiv.subRight (1 : ZMod m)) v.1).trans
        ((mem_reducedRootsSubmoduleR m v.1).mp v.2)⟩
    map_add' := fun _ _ => Subtype.ext (by ext i; rfl)
    map_smul' := fun _ _ => Subtype.ext (by ext i; rfl)
    left_inv := fun v => Subtype.ext (by ext i; simp)
    right_inv := fun v => Subtype.ext (by ext i; simp) }

/-- The cyclic monodromy automorphism on `H̃₀(μ_m; ℤ)` induced by `i ↦ i + 1` on `ZMod m`. -/
def torusKnotCyclicShiftHomology (m : ℕ) [NeZero m] :
    TorusKnotReducedRootsHomology m ≃ₗ[ℤ] TorusKnotReducedRootsHomology m :=
  ((reducedRootsLinearEquivSubmodule m).trans (shiftMapR ℤ m)).trans
    (reducedRootsLinearEquivSubmodule m).symm

@[simp, grind =] theorem torusKnotCyclicShiftHomology_apply (m : ℕ) [NeZero m]
    (v : TorusKnotReducedRootsHomology m) (i : ZMod m) :
    (torusKnotCyclicShiftHomology m v).val i = v.val (i + 1) := by rfl

@[simp, grind =] theorem torusKnotCyclicShiftHomology_symm_apply (m : ℕ) [NeZero m]
    (v : TorusKnotReducedRootsHomology m) (i : ZMod m) :
    ((torusKnotCyclicShiftHomology m).symm v).val i = v.val (i - 1) := by rfl

/-- The Sebastiani–Thom first homology `H₁(F_{p,q}; ℤ) ≅ H̃₀(μ_p; ℤ) ⊗_ℤ H̃₀(μ_q; ℤ)` of the
Milnor fiber of `f(z₁, z₂) = z₁^p + z₂^q`. -/
@[ext]
structure TorusKnotMilnorFiberH1 (p q : ℕ) [NeZero p] [NeZero q] where
  /-- Underlying tensor in `H̃₀(μ_p; ℤ) ⊗_ℤ H̃₀(μ_q; ℤ)`. -/
  toTensor : TorusKnotReducedRootsHomology p ⊗[ℤ] TorusKnotReducedRootsHomology q

instance instAddCommGroupTorusKnotMilnorFiberH1 (p q : ℕ) [NeZero p] [NeZero q] :
    AddCommGroup (TorusKnotMilnorFiberH1 p q) :=
  let _ : Zero (TorusKnotMilnorFiberH1 p q) := ⟨⟨0⟩⟩
  let _ : Add (TorusKnotMilnorFiberH1 p q) := ⟨fun u v => ⟨u.toTensor + v.toTensor⟩⟩
  let _ : Neg (TorusKnotMilnorFiberH1 p q) := ⟨fun u => ⟨-u.toTensor⟩⟩
  let _ : Sub (TorusKnotMilnorFiberH1 p q) := ⟨fun u v => ⟨u.toTensor - v.toTensor⟩⟩
  let _ : SMul ℕ (TorusKnotMilnorFiberH1 p q) := ⟨fun n u => ⟨n • u.toTensor⟩⟩
  let _ : SMul ℤ (TorusKnotMilnorFiberH1 p q) := ⟨fun n u => ⟨n • u.toTensor⟩⟩
  Function.Injective.addCommGroup TorusKnotMilnorFiberH1.toTensor
    (fun _ _ h => TorusKnotMilnorFiberH1.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem card_zmod_ne_zero (m : ℕ) [NeZero m] : Fintype.card {i : ZMod m // i ≠ 0} = m - 1 :=
  by rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]

private noncomputable def reducedRootsBasisR (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    Module.Basis {i : ZMod m // i ≠ 0} R (reducedRootsSubmoduleR R m) :=
  (Pi.basisFun R {i : ZMod m // i ≠ 0}).map (reducedRootsCoordEquivR R m).symm

private noncomputable def reducedRootsBasisZ (m : ℕ) [NeZero m] :
    Module.Basis {i : ZMod m // i ≠ 0} ℤ (TorusKnotReducedRootsHomology m) :=
  (Pi.basisFun ℤ {i : ZMod m // i ≠ 0}).map (torusKnotReducedRootsCoordEquiv m).symm

private noncomputable def milnorCoordEquivZ (p q : ℕ) [NeZero p] [NeZero q] :
    TorusKnotMilnorFiberH1 p q ≃ₗ[ℤ] ({i : ZMod p // i ≠ 0} × {j : ZMod q // j ≠ 0} → ℤ) :=
  let b := (reducedRootsBasisZ p).tensorProduct (reducedRootsBasisZ q)
  AddEquiv.toIntLinearEquiv
    { toFun := fun x => b.equivFun x.toTensor, invFun := fun c => ⟨b.equivFun.symm c⟩
      left_inv := fun x => TorusKnotMilnorFiberH1.ext (b.equivFun.symm_apply_apply x.toTensor)
      right_inv := fun c => b.equivFun.apply_symm_apply c
      map_add' := fun x y => map_add b.equivFun x.toTensor y.toTensor }

instance instModuleFreeTorusKnotMilnorFiberH1 (p q : ℕ) [NeZero p] [NeZero q] :
    Module.Free ℤ (TorusKnotMilnorFiberH1 p q) := Module.Free.of_equiv (milnorCoordEquivZ p q).symm

instance instModuleFiniteTorusKnotMilnorFiberH1 (p q : ℕ) [NeZero p] [NeZero q] :
    Module.Finite ℤ (TorusKnotMilnorFiberH1 p q) := Module.Finite.equiv (milnorCoordEquivZ p q).symm

private noncomputable def milnorBasisZ (p q : ℕ) [NeZero p] [NeZero q] :
    Module.Basis ({i : ZMod p // i ≠ 0} × {j : ZMod q // j ≠ 0}) ℤ (TorusKnotMilnorFiberH1 p q) :=
  (Pi.basisFun ℤ ({i : ZMod p // i ≠ 0} × {j : ZMod q // j ≠ 0})).map (milnorCoordEquivZ p q).symm

/-- The algebraic Milnor monodromy operator on `H₁(F_{p,q}; ℤ)` induced by the tensor product of
cyclic shifts on `μ_p` and `μ_q`. -/
def torusKnotMilnorMonodromy (p q : ℕ) [NeZero p] [NeZero q] :
    TorusKnotMilnorFiberH1 p q →ₗ[ℤ] TorusKnotMilnorFiberH1 p q :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => ⟨TensorProduct.map (torusKnotCyclicShiftHomology p).toLinearMap
        (torusKnotCyclicShiftHomology q).toLinearMap x.toTensor⟩
      map_zero' := TorusKnotMilnorFiberH1.ext (map_zero _)
      map_add' := fun x y => TorusKnotMilnorFiberH1.ext (map_add _ x.toTensor y.toTensor) }

@[simp, grind =] theorem torusKnotMilnorMonodromy_tmul (p q : ℕ) [NeZero p] [NeZero q]
    (u : TorusKnotReducedRootsHomology p) (v : TorusKnotReducedRootsHomology q) :
    (torusKnotMilnorMonodromy p q ⟨u ⊗ₜ[ℤ] v⟩).toTensor =
      (torusKnotCyclicShiftHomology p u) ⊗ₜ[ℤ] (torusKnotCyclicShiftHomology q v) :=
  TensorProduct.map_tmul _ _ u v

/-- The reduced 0-th homology `H̃₀(μ_m; ℤ)` has rank `m - 1`. -/
theorem torusKnotReducedRootsHomology_finrank (m : ℕ) [NeZero m] :
    Module.finrank ℤ (TorusKnotReducedRootsHomology m) = m - 1 := by
  rw [Module.finrank_eq_card_basis (reducedRootsBasisZ m), card_zmod_ne_zero]

/-- The Milnor fiber first homology `H₁(F_{p,q}; ℤ)` has rank `(p - 1) * (q - 1)`. -/
theorem torusKnotMilnorFiberH1_finrank (p q : ℕ) [NeZero p] [NeZero q] :
    Module.finrank ℤ (TorusKnotMilnorFiberH1 p q) = (p - 1) * (q - 1) := by
  rw [Module.finrank_eq_card_basis (milnorBasisZ p q), Fintype.card_prod, card_zmod_ne_zero,
    card_zmod_ne_zero]

private theorem toMatrix_shiftMapC (m : ℕ) [NeZero m] :
    LinearMap.toMatrix (reducedRootsBasisR ℂ m) (reducedRootsBasisR ℂ m)
        (shiftMapR ℂ m).toLinearMap =
      (LinearMap.toMatrix (reducedRootsBasisZ m) (reducedRootsBasisZ m)
        (torusKnotCyclicShiftHomology m).toLinearMap).map (Int.castRingHom ℂ) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Matrix.map_apply, reducedRootsBasisR, reducedRootsBasisZ,
    Module.Basis.map_repr, Module.Basis.map_apply, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (reducedRootsCoordEquivR ℂ m (shiftMapR ℂ m ((reducedRootsCoordEquivR ℂ m).symm
    (Pi.single j 1)))) i = (Int.castRingHom ℂ) (reducedRootsCoordEquivR ℤ m
      (shiftMapR ℤ m ((reducedRootsCoordEquivR ℤ m).symm (Pi.single j 1))) i)
  simp only [reducedRootsCoordEquivR, shiftMapR, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, LinearEquiv.coe_symm_mk]
  by_cases h0 : i.1 + 1 = 0 <;> simp [h0, Pi.single_apply]

private theorem toMatrix_tensorProduct_map_apply {R ι₁ ι₂ M N : Type*} [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (bM : Module.Basis ι₁ R M) (bN : Module.Basis ι₂ R N)
    (f : M →ₗ[R] M) (g : N →ₗ[R] N) (p q : ι₁ × ι₂) :
    LinearMap.toMatrix (bM.tensorProduct bN) (bM.tensorProduct bN) (TensorProduct.map f g) p q =
      LinearMap.toMatrix bM bM f p.1 q.1 * LinearMap.toMatrix bN bN g p.2 q.2 := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  simp [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

private theorem toMatrix_milnorMonodromy_map_complex (p q : ℕ) [NeZero p] [NeZero q] :
    (LinearMap.toMatrix (milnorBasisZ p q) (milnorBasisZ p q)
        (torusKnotMilnorMonodromy p q)).map (Int.castRingHom ℂ) =
      LinearMap.toMatrix ((reducedRootsBasisR ℂ p).tensorProduct (reducedRootsBasisR ℂ q))
        ((reducedRootsBasisR ℂ p).tensorProduct (reducedRootsBasisR ℂ q))
        (TensorProduct.map (shiftMapR ℂ p).toLinearMap (shiftMapR ℂ q).toLinearMap) := by
  let bZ := (reducedRootsBasisZ p).tensorProduct (reducedRootsBasisZ q)
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hZ : LinearMap.toMatrix (milnorBasisZ p q) (milnorBasisZ p q)
        (torusKnotMilnorMonodromy p q) (i₁, i₂) (j₁, j₂) =
      LinearMap.toMatrix bZ bZ (TensorProduct.map (torusKnotCyclicShiftHomology p).toLinearMap
        (torusKnotCyclicShiftHomology q).toLinearMap) (i₁, i₂) (j₁, j₂) := by
    simp only [LinearMap.toMatrix_apply, milnorBasisZ, Module.Basis.map_repr,
      Module.Basis.map_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Pi.basisFun_repr,
      Pi.basisFun_apply]
    change bZ.equivFun (TensorProduct.map _ _ (bZ.equivFun.symm (Pi.single (j₁, j₂) 1))) (i₁, i₂) =
      bZ.repr (TensorProduct.map _ _ (bZ (j₁, j₂))) (i₁, i₂)
    rw [show bZ.equivFun.symm (Pi.single (j₁, j₂) (1 : ℤ)) = bZ (j₁, j₂) from
      bZ.equivFun.injective <| by
        rw [bZ.equivFun.apply_symm_apply]; ext k; simp [Pi.single_apply, eq_comm]]; rfl
  rw [Matrix.map_apply, hZ, toMatrix_tensorProduct_map_apply, toMatrix_tensorProduct_map_apply,
    map_mul]
  simpa [Matrix.map_apply] using congrArg₂ (· * ·)
    (congrFun (congrFun (toMatrix_shiftMapC p) i₁) j₁).symm
    (congrFun (congrFun (toMatrix_shiftMapC q) i₂) j₂).symm

private noncomputable def primRootC (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

private theorem isPrimitiveRoot_primRootC (m : ℕ) [NeZero m] : IsPrimitiveRoot (primRootC m) m :=
  Complex.isPrimitiveRoot_exp m (NeZero.ne m)

private noncomputable def shiftEigenvector (m : ℕ) [NeZero m] (k : {k : ZMod m // k ≠ 0}) :
    reducedRootsSubmoduleR ℂ m :=
  ⟨fun i => primRootC m ^ (k.1.val * i.val), by
    rw [mem_reducedRootsSubmoduleR]
    have hζ := isPrimitiveRoot_primRootC m
    have hkpos : 0 < k.1.val := Nat.pos_of_ne_zero fun h =>
      k.2 (by simpa [h] using (ZMod.natCast_zmod_val k.1).symm)
    have hne : primRootC m ^ k.1.val ≠ 1 := fun h1 =>
      absurd (Nat.le_of_dvd hkpos (hζ.dvd_of_pow_eq_one k.1.val h1)) (not_le.mpr (ZMod.val_lt k.1))
    have hpow : (primRootC m ^ k.1.val) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [show ∑ i : ZMod m, primRootC m ^ (k.1.val * i.val) =
        ∑ r ∈ Finset.range m, (primRootC m ^ k.1.val) ^ r from
      Finset.sum_nbij' (fun i => i.val) (fun r => (r : ZMod m))
        (fun i _ => Finset.mem_range.mpr (ZMod.val_lt i)) (fun _ _ => Finset.mem_univ _)
        (fun i _ => ZMod.natCast_zmod_val i)
        (fun _ hr => ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)) (fun _ _ => pow_mul _ _ _)]
    have hgeom := geom_sum_mul (primRootC m ^ k.1.val) m; rw [hpow, sub_self] at hgeom
    exact mul_right_cancel₀ (sub_ne_zero.mpr hne) (hgeom.trans (zero_mul _).symm)⟩

private theorem shiftMapC_shiftEigenvector (m : ℕ) [NeZero m] (k : {k : ZMod m // k ≠ 0}) :
    (shiftMapR ℂ m).toLinearMap (shiftEigenvector m k) =
      (primRootC m ^ k.1.val) • shiftEigenvector m k := by
  apply Subtype.ext; funext i
  simp only [shiftMapR, shiftEigenvector, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
    Pi.smul_apply, smul_eq_mul]
  have hmod : (i + 1 : ZMod m).val = (i.val + 1) % m := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod]; simp [Nat.add_mod]
  have hdiv : k.1.val * (i.val + 1) =
      k.1.val * ((i.val + 1) % m) + m * (k.1.val * ((i.val + 1) / m)) := by
    have := Nat.mod_add_div (i.val + 1) m; nlinarith
  have hm1 : primRootC m ^ (m * (k.1.val * ((i.val + 1) / m))) = 1 := by
    rw [pow_mul, (isPrimitiveRoot_primRootC m).pow_eq_one, one_pow]
  rw [hmod, ← show primRootC m ^ (k.1.val * (i.val + 1)) =
      primRootC m ^ (k.1.val * ((i.val + 1) % m)) by rw [hdiv, pow_add, hm1, mul_one], ← pow_add]
  ring_nf

private noncomputable def shiftEigenbasis (m : ℕ) [NeZero m] :
    Module.Basis {k : ZMod m // k ≠ 0} ℂ (reducedRootsSubmoduleR ℂ m) := by
  have hli : LinearIndependent ℂ (shiftEigenvector m) :=
    Module.End.eigenvectors_linearIndependent' (shiftMapR ℂ m).toLinearMap
      (fun k : {k : ZMod m // k ≠ 0} => primRootC m ^ k.1.val)
      (fun k₁ k₂ h => Subtype.ext (ZMod.val_injective m
        ((isPrimitiveRoot_primRootC m).pow_inj (ZMod.val_lt k₁.1) (ZMod.val_lt k₂.1) h)))
      (shiftEigenvector m)
      (fun k => ⟨Module.End.mem_eigenspace_iff.mpr (shiftMapC_shiftEigenvector m k), fun h0 => by
        have hv0 := congrFun (congrArg Subtype.val h0) (0 : ZMod m)
        simp [shiftEigenvector] at hv0⟩)
  exact Module.Basis.mk hli <| le_of_eq (Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hli, Module.finrank_eq_card_basis (reducedRootsBasisR ℂ m)]).symm

private theorem charpoly_milnorMonodromy_complex_prod (p q : ℕ) [NeZero p] [NeZero q] :
    (torusKnotMilnorMonodromy p q).charpoly.map (Int.castRingHom ℂ) =
      ∏ j : {j : ZMod p // j ≠ 0}, ∏ k : {k : ZMod q // k ≠ 0},
        (Polynomial.X - Polynomial.C (primRootC p ^ j.1.val * primRootC q ^ k.1.val)) := by
  let fC := TensorProduct.map (shiftMapR ℂ p).toLinearMap (shiftMapR ℂ q).toLinearMap
  let bC := (reducedRootsBasisR ℂ p).tensorProduct (reducedRootsBasisR ℂ q)
  let b := (shiftEigenbasis p).tensorProduct (shiftEigenbasis q)
  have hsim : (LinearMap.toMatrix bC bC fC).charpoly = (LinearMap.toMatrix b b fC).charpoly := by
    let P := LinearMap.toMatrix b bC LinearMap.id; let Q := LinearMap.toMatrix bC b LinearMap.id
    have hPQ : Q * P = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
    have hfac : LinearMap.toMatrix bC bC fC = P * (LinearMap.toMatrix b b fC * Q) := by
      simp [P, Q]
    rw [hfac, Matrix.charpoly_mul_comm, mul_assoc, hPQ, mul_one]
  have hmat : ∀ (m : ℕ) [NeZero m] (i j : {k : ZMod m // k ≠ 0}),
      LinearMap.toMatrix (shiftEigenbasis m) (shiftEigenbasis m) (shiftMapR ℂ m).toLinearMap i j =
        if i = j then primRootC m ^ j.1.val else 0 := fun m _ i j => by
    rw [LinearMap.toMatrix_apply]
    have hvec : shiftEigenbasis m j = shiftEigenvector m j := by simp [shiftEigenbasis]
    rw [hvec, shiftMapC_shiftEigenvector, ← hvec, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hdiag : LinearMap.toMatrix b b fC =
      Matrix.diagonal (fun jk : {j : ZMod p // j ≠ 0} × {k : ZMod q // k ≠ 0} =>
        primRootC p ^ jk.1.1.val * primRootC q ^ jk.2.1.val) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [toMatrix_tensorProduct_map_apply, hmat p, hmat q, Matrix.diagonal_apply]
    by_cases hp1 : i₁ = j₁ <;> by_cases hq1 : i₂ = j₂ <;> simp [hp1, hq1]
  rw [← LinearMap.charpoly_toMatrix _ (milnorBasisZ p q), ← Matrix.charpoly_map,
    toMatrix_milnorMonodromy_map_complex, hsim, hdiag, Matrix.charpoly_diagonal,
    Fintype.prod_prod_type]

section
open Polynomial

private theorem X_pow_sub_one_eq_prod_zmod (n : ℕ) [NeZero n] :
    (X ^ n - 1 : ℂ[X]) = ∏ r : ZMod n, (X - C (primRootC n ^ r.val)) := by
  have hζ := isPrimitiveRoot_primRootC n
  have hmonL : (X ^ n - 1 : ℂ[X]).Monic := monic_X_pow_sub_C 1 (NeZero.ne n)
  have hmonR : (∏ r : ZMod n, (X - C (primRootC n ^ r.val))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdvd : (∏ r : ZMod n, (X - C (primRootC n ^ r.val))) ∣ (X ^ n - 1 : ℂ[X]) :=
    Finset.prod_dvd_of_coprime
      (fun r _ s _ hrs => isCoprime_X_sub_C_of_isUnit_sub <| isUnit_iff_ne_zero.mpr <|
        sub_ne_zero.mpr fun h => hrs (ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt r)
          (ZMod.val_lt s) h)))
      (fun r _ => by
        rw [dvd_iff_isRoot, IsRoot.def]; simp only [eval_sub, eval_pow, eval_X, eval_one]
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self])
  rcases hdvd with ⟨g, hg⟩
  have hdegL : (X ^ n - 1 : ℂ[X]).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (n := n) (a := (1 : ℂ))
  have hdegR : (∏ r : ZMod n, (X - C (primRootC n ^ r.val))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
      mul_one]
  have hdegG : g.natDegree = 0 := by
    have hgne : g ≠ 0 := fun h0 => hmonL.ne_zero (by rw [hg, h0, mul_zero])
    have hsum := natDegree_mul hmonR.ne_zero hgne; rw [← hg, hdegL, hdegR] at hsum; omega
  have hgmon : g.Monic := by
    have hlc := congrArg leadingCoeff hg
    rw [hmonL.leadingCoeff, leadingCoeff_mul, hmonR.leadingCoeff, one_mul] at hlc; exact hlc.symm
  rw [hg, eq_one_of_monic_natDegree_zero hgmon hdegG, mul_one]

private theorem primRootC_mul_pow_eq (p q : ℕ) [NeZero p] [NeZero q] (j : ZMod p) (k : ZMod q) :
    primRootC p ^ j.val * primRootC q ^ k.val =
      primRootC (p * q) ^ ((q * j.val + p * k.val : ZMod (p * q))).val := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpq : primRootC (p * q) ^ q = primRootC p := by
    simp only [primRootC, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have hqp : primRootC (p * q) ^ p = primRootC q := by
    simp only [primRootC, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  rw [← hpq, ← hqp, ← pow_mul, ← pow_mul, ← pow_add,
    show ((q * j.val + p * k.val : ZMod (p * q))).val = (q * j.val + p * k.val) % (p * q) by
      simpa [Nat.cast_add, Nat.cast_mul] using ZMod.val_natCast (n :=
        p * q) (q * j.val + p * k.val)]
  conv_lhs =>
    rw [(Nat.mod_add_div (q * j.val + p * k.val) (p * q)).symm, pow_add, pow_mul,
      (isPrimitiveRoot_primRootC (p * q)).pow_eq_one, one_pow, mul_one]

/-- **Rational Alexander-Laurent Identity for the Torus Knot Milnor Monodromy**:
for coprime `p, q` with `1 ≤ p, 1 ≤ q`,
`(torusKnotMilnorMonodromy p q).charpoly * (X^p - 1) * (X^q - 1) = (X^(p*q) - 1) * (X - 1)`. -/
theorem torusKnotMilnorMonodromy_charpoly_rational_identity {p q : ℕ} [NeZero p] [NeZero q]
    (hcop : Nat.Coprime p q) :
    (torusKnotMilnorMonodromy p q).charpoly * (X ^ p - 1) * (X ^ q - 1) =
      (X ^ (p * q) - 1) * (X - 1) := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
    charpoly_milnorMonodromy_complex_prod]
  rw [X_pow_sub_one_eq_prod_zmod p, X_pow_sub_one_eq_prod_zmod q,
    X_pow_sub_one_eq_prod_zmod (p * q)]
  let f : ZMod p × ZMod q → ZMod (p * q) := fun jk => (q * jk.1.val + p * jk.2.val : ZMod (p * q))
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    intro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
    have hdiff : ((((q : ℤ) * j₁.val + p * k₁.val) - ((q : ℤ) * j₂.val + p * k₂.val) : ℤ) :
        ZMod (p * q)) = 0 := by push_cast; exact sub_eq_zero.mpr h
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff with ⟨m, hm⟩
    have hcopZ : IsCoprime (p : ℤ) (q : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop.gcd_eq_one)
    have hj_dvd : (p : ℤ) ∣ (j₁.val - j₂.val : ℤ) :=
      hcopZ.dvd_of_dvd_mul_left ⟨(q : ℤ) * m - (k₁.val - k₂.val), by push_cast at hm; linarith⟩
    have hk_dvd : (q : ℤ) ∣ (k₁.val - k₂.val : ℤ) :=
      hcopZ.symm.dvd_of_dvd_mul_left ⟨(p : ℤ) * m - (j₁.val - j₂.val), by push_cast at hm; linarith⟩
    exact Prod.ext
      (by simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hj_dvd)
      (by simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk_dvd),
    by simp [Fintype.card_prod, ZMod.card]⟩
  have hprod_pq : ∏ r : ZMod (p * q), (X - C (primRootC (p * q) ^ r.val)) =
      ∏ j : ZMod p, ∏ k : ZMod q, (X - C (primRootC p ^ j.val * primRootC q ^ k.val)) := by
    rw [← Fintype.prod_prod_type (f := fun jk : ZMod p × ZMod q =>
      X - C (primRootC p ^ jk.1.val * primRootC q ^ jk.2.val))]
    exact (Fintype.prod_bijective f hf_bij _ _ fun ⟨j, k⟩ => by
      rw [primRootC_mul_pow_eq p q j k]).symm
  have hsplit : ∀ (m : ℕ) [NeZero m] (g : ZMod m → ℂ[X]),
      (∏ i : ZMod m, g i) = g 0 * ∏ i : {i : ZMod m // i ≠ 0}, g i.1 := fun m _ g => by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ (0 : ZMod m))]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase (0 : ZMod m)) (p := (· ≠ 0)) (fun _ => by simp) g
  rw [hprod_pq, hsplit p (fun j => ∏ k : ZMod q, (X -
    C (primRootC p ^ j.val * primRootC q ^ k.val))),
    hsplit q (fun k => X - C (primRootC p ^ (0 : ZMod p).val * primRootC q ^ k.val)),
    hsplit p (fun j => X - C (primRootC p ^ j.val)),
    hsplit q (fun k => X - C (primRootC q ^ k.val)),
    show (∏ j : {j : ZMod p // j ≠ 0}, ∏ k : ZMod q,
        (X - C (primRootC p ^ j.1.val * primRootC q ^ k.val))) =
      (∏ j : {j : ZMod p // j ≠ 0}, (X - C (primRootC p ^ j.1.val))) *
      (∏ j : {j : ZMod p // j ≠ 0}, ∏ k : {k : ZMod q // k ≠ 0},
        (X - C (primRootC p ^ j.1.val * primRootC q ^ k.1.val))) by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [hsplit q]; simp]
  simp only [ZMod.val_zero, pow_zero, one_mul, map_one]; ring

/-- **Exact Cyclotomic Factorization of the Torus Knot Milnor Monodromy**:
for coprime `p, q` with `1 ≤ p, 1 ≤ q`, `(torusKnotMilnorMonodromy p q).charpoly` equals
`∏ d ∈ (p * q).divisors.filter (fun d => ¬ d ∣ p ∧ ¬ d ∣ q), Polynomial.cyclotomic d ℤ`. -/
theorem torusKnotMilnorMonodromy_charpoly_eq_prod_cyclotomic {p q : ℕ} [NeZero p] [NeZero q]
    (hcop : Nat.Coprime p q) :
    (torusKnotMilnorMonodromy p q).charpoly =
      ∏ d ∈ (p * q).divisors.filter (fun d => ¬ d ∣ p ∧ ¬ d ∣ q), cyclotomic d ℤ := by
  have hp0 := Nat.pos_of_ne_zero (NeZero.ne p); have hq0 := Nat.pos_of_ne_zero (NeZero.ne q)
  have hpq0 := Nat.mul_pos hp0 hq0
  have hcyc : (∏ d ∈ (p * q).divisors.filter (fun d => ¬ d ∣ p ∧ ¬ d ∣ q), cyclotomic d ℤ) *
      (X ^ p - 1) * (X ^ q - 1) = (X ^ (p * q) - 1) * (X - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hp0 ℤ, ← prod_cyclotomic_eq_X_pow_sub_one hq0 ℤ,
      ← prod_cyclotomic_eq_X_pow_sub_one hpq0 ℤ, ← cyclotomic_one ℤ, mul_assoc]
    have hinter : p.divisors ∩ q.divisors = {1} := by
      ext d; simp only [Finset.mem_inter, Nat.mem_divisors, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hdp, _⟩, ⟨hdq, _⟩⟩ => Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdp hdq),
        fun h => h ▸ ⟨⟨one_dvd p, hp0.ne'⟩, ⟨one_dvd q, hq0.ne'⟩⟩⟩
    rw [← Finset.prod_union_inter, hinter, Finset.prod_singleton, ← mul_assoc]; congr 1
    have hdisj : Disjoint ((p * q).divisors.filter (fun d => ¬ d ∣ p ∧ ¬ d ∣ q))
        (p.divisors ∪ q.divisors) := Finset.disjoint_left.mpr fun d hd hmem => by
      simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_divisors] at hd hmem
      exact hmem.elim (fun h => hd.2.1 h.1) (fun h => hd.2.2 h.1)
    have hunion : (p * q).divisors.filter (fun d => ¬ d ∣ p ∧ ¬ d ∣ q) ∪
        (p.divisors ∪ q.divisors) = (p * q).divisors := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun h => h.elim And.left (fun h' => h'.elim
          (fun ⟨hdp, _⟩ => ⟨dvd_mul_of_dvd_left hdp q, hpq0.ne'⟩)
          (fun ⟨hdq, _⟩ => ⟨dvd_mul_of_dvd_right hdq p, hpq0.ne'⟩)), fun h => ?_⟩
      by_cases hdp : d ∣ p
      · exact Or.inr (Or.inl ⟨hdp, hp0.ne'⟩)
      · by_cases hdq : d ∣ q
        · exact Or.inr (Or.inr ⟨hdq, hq0.ne'⟩)
        · exact Or.inl ⟨h, hdp, hdq⟩
    rw [← Finset.prod_union hdisj, hunion]
  exact mul_right_cancel₀ (b := (X ^ p - 1 : ℤ[X]) * (X ^ q - 1))
    (mul_ne_zero (monic_X_pow_sub_C (1 : ℤ) hp0.ne').ne_zero
      (monic_X_pow_sub_C (1 : ℤ) hq0.ne').ne_zero)
    (by rw [← mul_assoc, torusKnotMilnorMonodromy_charpoly_rational_identity hcop, ← hcyc,
      mul_assoc])

private theorem two_charpoly_mul_X_add_one {q : ℕ} [NeZero q] (hcop : Nat.Coprime 2 q) :
    (torusKnotMilnorMonodromy 2 q).charpoly * (X + 1) = X ^ q + 1 := by
  apply mul_right_cancel₀ (b := (X ^ q - 1 : ℤ[X]) * (X - 1))
    (mul_ne_zero (monic_X_pow_sub_C (1 : ℤ) (NeZero.ne q)).ne_zero (monic_X_sub_C (1 : ℤ)).ne_zero)
  have h1 : (X ^ 2 - 1 : ℤ[X]) = (X + 1) * (X - 1) := by ring
  have h2 : (X ^ (2 * q) - 1 : ℤ[X]) = (X ^ q + 1) * (X ^ q - 1) := by rw [mul_comm, pow_mul]; ring
  calc (torusKnotMilnorMonodromy 2 q).charpoly * (X + 1) * ((X ^ q - 1) * (X - 1))
      = (torusKnotMilnorMonodromy 2 q).charpoly * (X ^ 2 - 1) * (X ^ q - 1) := by rw [h1]; ring
    _ = (X ^ (2 * q) - 1) * (X - 1) := torusKnotMilnorMonodromy_charpoly_rational_identity hcop
    _ = (X ^ q + 1) * ((X ^ q - 1) * (X - 1)) := by rw [h2]; ring

/-- For odd `q` (`Nat.Coprime 2 q`), `(torusKnotMilnorMonodromy 2 q).charpoly` equals the
alternating sum `∑ k ∈ Finset.range q, (-1)^k * X^k`. -/
theorem torusKnotMilnorMonodromy_two_charpoly_eq_alternating_sum {q : ℕ} [NeZero q]
    (hcop : Nat.Coprime 2 q) :
    (torusKnotMilnorMonodromy 2 q).charpoly = ∑ k ∈ Finset.range q, (-1 : ℤ[X]) ^ k * X ^ k := by
  have hodd : Odd q := Nat.odd_iff.mpr (by
    have h2 : ¬ 2 ∣ q := fun hd => by have := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd; omega
    omega)
  have hsum : (∑ k ∈ Finset.range q, (-1 : ℤ[X]) ^ k * X ^ k) * (X + 1) = X ^ q + 1 := by
    have hg := geom_sum_mul (-X : ℤ[X]) q
    have hneg : (-X : ℤ[X]) ^ q = -X ^ q := by rw [neg_pow, hodd.neg_one_pow, neg_one_mul]
    rw [show ∑ k ∈ Finset.range q, (-1 : ℤ[X]) ^ k * X ^ k = ∑ k ∈ Finset.range q, (-X : ℤ[X]) ^ k
      from Finset.sum_congr rfl fun k _ => by rw [← mul_pow, neg_one_mul]]
    linear_combination -hg - hneg
  exact mul_right_cancel₀ (by simpa [sub_neg_eq_add] using (monic_X_sub_C (-1 : ℤ)).ne_zero)
    ((two_charpoly_mul_X_add_one hcop).trans hsum.symm)

private theorem twoStrand_conway_laurent_identity (n : ℕ) :
    eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))
        (TauCeti.MarkovBraid.conwayPolynomial ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 ^ (n : ℤ)⟩) *
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) =
    LaurentPolynomial.T (n : ℤ) -
      (-1 : LaurentPolynomial ℤ) ^ n * LaurentPolynomial.T (-(n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [TauCeti.MarkovBraid.conwayPolynomial_one]
    | 1 =>
      have h1 : TauCeti.MarkovBraid.conwayPolynomial
          ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 ^ (1 : ℤ)⟩ = 1 := by
        rw [zpow_one]; exact TauCeti.markovEquiv_sigma_last_one_one.conwayPolynomial_eq.trans
          (by simp [TauCeti.MarkovBraid.conwayPolynomial_one])
      rw [Nat.cast_one, h1]; simp
    | m + 2 =>
      let σ := TauCeti.BraidGroup.sigma (n := 2) 0
      have hskein := TauCeti.MarkovBraid.conwayPolynomial_skein (n := 1) (b := σ ^ (m + 1 : ℤ))
        (c := 1) 0
      rw [show σ ^ (m + 1 : ℤ) * σ * 1 = σ ^ ((m + 2 : ℕ) : ℤ) by
            rw [mul_one, ← zpow_add_one]; push_cast; ring_nf,
        show σ ^ (m + 1 : ℤ) * σ⁻¹ * 1 = σ ^ (m : ℤ) by rw [mul_one, ← zpow_sub_one]; ring_nf,
        show σ ^ (m + 1 : ℤ) * 1 = σ ^ ((m + 1 : ℕ) : ℤ) by rw [mul_one]; push_cast; rfl] at hskein
      rw [eq_add_of_sub_eq' hskein, eval₂_add, eval₂_mul, eval₂_X, add_mul, mul_assoc,
        ih m (by omega), ih (m + 1) (by omega)]
      let T := (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ)
      have hT : ∀ a b : ℤ, T a * T b = T (a + b) := fun a b => (LaurentPolynomial.T_add a b).symm
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
      calc (T m - (-1) ^ m * T (-m)) + (T 1 - T (-1)) * (T (m + 1) - (-1) ^ m * (-1) * T (-(m + 1)))
          = T m - (-1) ^ m * T (-m) + (T 1 * T (m + 1) - T (-1) * T (m + 1)) +
            (-1) ^ m * (T 1 * T (-(m + 1)) - T (-1) * T (-(m + 1))) := by ring
        _ = T (m + 2) - (-1) ^ m * (-1) * (-1) * T (-(m + 2)) := by rw [hT, hT, hT, hT]; ring_nf

/-- **Conway–Milnor Specialization on `(2, q)` Torus Knots**:
for odd `q` (`Nat.Coprime 2 q`), the Milnor monodromy characteristic polynomial evaluated at `T²`
recovers the Conway polynomial of the two-strand torus knot braid `σ₀^q` evaluated at `T - T⁻¹`,
up to the symmetrizing monomial `T^(q - 1)`. -/
theorem torusKnotMilnorMonodromy_two_conway_bridge {q : ℕ} [NeZero q] (hcop : Nat.Coprime 2 q) :
    LaurentPolynomial.T ((q : ℤ) - 1) *
      eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))
        (TauCeti.MarkovBraid.conwayPolynomial ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 ^ (q : ℤ)⟩) =
    eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2) (torusKnotMilnorMonodromy 2 q).charpoly := by
  let T := (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ)
  have hodd : Odd q := Nat.odd_iff.mpr (by
    have h2 : ¬ 2 ∣ q := fun hd => by have := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd; omega
    omega)
  have hne : T 1 + T (-1) ≠ 0 := fun h0 => by
    have htoL : (X ^ 2 + 1 : ℤ[X]).toLaurent = 0 := by
      calc (X ^ 2 + 1 : ℤ[X]).toLaurent = T 1 * (T 1 + T (-1)) := by
            rw [map_add, map_pow, map_one, toLaurent_X, LaurentPolynomial.T_pow, mul_add,
              ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
        _ = 0 := by rw [h0, mul_zero]
    have hval := congrArg (eval 0)
      (toLaurent_injective (htoL.trans (map_zero _).symm)); simp at hval
  apply mul_right_cancel₀ hne
  rw [mul_assoc, twoStrand_conway_laurent_identity q, hodd.neg_one_pow]
  have hchar : eval₂ LaurentPolynomial.C (T 2) (torusKnotMilnorMonodromy 2 q).charpoly *
      (T 2 + 1) = T (2 * (q : ℤ)) + 1 := by
    simpa [T, eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, LaurentPolynomial.T_pow,
      mul_comm (q : ℤ) 2] using
      congrArg (eval₂ LaurentPolynomial.C (T 2)) (two_charpoly_mul_X_add_one hcop)
  have hfac : T 1 + T (-1) = (T 2 + 1) * T (-1) := by
    rw [add_mul, one_mul, ← LaurentPolynomial.T_add]; norm_num; rfl
  have he1 : (q : ℤ) - 1 + (q : ℤ) = 2 * (q : ℤ) + (-1 : ℤ) := by ring
  have he2 : (q : ℤ) - 1 + -(q : ℤ) = (-1 : ℤ) := by ring
  calc T ((q : ℤ) - 1) * (T (q : ℤ) - -1 * T (-(q : ℤ)))
      = (T (2 * (q : ℤ)) + 1) * T (-1) := by
        rw [neg_one_mul, sub_neg_eq_add, mul_add, add_mul, one_mul,
          ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, he1, he2]
    _ = eval₂ LaurentPolynomial.C (T 2) (torusKnotMilnorMonodromy 2 q).charpoly * (T 2 + 1) *
          T (-1) := by rw [← hchar]
    _ = eval₂ LaurentPolynomial.C (T 2) (torusKnotMilnorMonodromy 2 q).charpoly * (T 1 + T (-1)) :=
          by rw [mul_assoc, ← hfac]

/-- **Milnor Monodromy Cyclotomic Factorization Theorem for Torus Knots**:
for coprime `p, q` (`[NeZero p]`, `[NeZero q]`):
1. `(torusKnotMilnorMonodromy p q).charpoly` factors as `∏ d ∣ pq, d ∤ p, d ∤ q, Φ_d`,
2. `(torusKnotMilnorMonodromy p q).charpoly * (X^p - 1) * (X^q - 1) = (X^(p*q) - 1) * (X - 1)`,
3. `Module.finrank ℤ (TorusKnotMilnorFiberH1 p q) = (p - 1) * (q - 1)`. -/
theorem milnorMonodromy_torusKnot_cyclotomicFactor {p q : ℕ} [NeZero p] [NeZero q]
    (hcop : Nat.Coprime p q) :
    (torusKnotMilnorMonodromy p q).charpoly =
      ∏ d ∈ (p * q).divisors.filter (fun d => ¬ d ∣ p ∧ ¬ d ∣ q), cyclotomic d ℤ ∧
    (torusKnotMilnorMonodromy p q).charpoly * (X ^ p - 1) * (X ^ q - 1) =
      (X ^ (p * q) - 1) * (X - 1) ∧
    Module.finrank ℤ (TorusKnotMilnorFiberH1 p q) = (p - 1) * (q - 1) :=
  ⟨torusKnotMilnorMonodromy_charpoly_eq_prod_cyclotomic hcop,
    torusKnotMilnorMonodromy_charpoly_rational_identity hcop,
    torusKnotMilnorFiberH1_finrank p q⟩

/-! ## Concrete Positive and Negative Witnesses -/

/-- Non-degenerate witness: `TorusKnotGroup 2 3` is non-abelian with center `zpowers (x^2)`. -/
private theorem torusKnotGroup_trefoil_center_and_nonabelian_witness :
    TorusKnotGroup.x 2 3 * TorusKnotGroup.y 2 3 ≠ TorusKnotGroup.y 2 3 * TorusKnotGroup.x 2 3 ∧
    Subgroup.center (TorusKnotGroup 2 3) = Subgroup.zpowers (TorusKnotGroup.x 2 3 ^ 2) :=
  ⟨TorusKnotGroup.x_mul_y_ne_y_mul_x (by decide) (by decide),
    torusKnotGroup_center_eq_zpowers (by decide) (by decide)⟩

/-- Negative Schreier witness: `TorusKnotGroup 2 3` is not isomorphic to `TorusKnotGroup 2 5`. -/
private theorem schreierTheorem_trefoil_not_iso_cinquefoil_witness :
    ¬ Nonempty (TorusKnotGroup 2 3 ≃* TorusKnotGroup 2 5) := by
  rw [schreierTheorem_torusKnot_pQClassification (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]; decide

/-- Positive Milnor monodromy witness for `(2, 3)`: `charpoly = Φ₆(X) = X² - X + 1`. -/
private theorem milnorMonodromy_trefoil_charpoly_witness :
    (torusKnotMilnorMonodromy 2 3).charpoly = cyclotomic 6 ℤ ∧
    (torusKnotMilnorMonodromy 2 3).charpoly = X ^ 2 - X + 1 := by
  have h1 := torusKnotMilnorMonodromy_charpoly_eq_prod_cyclotomic (p := 2) (q := 3) (by decide)
  have hset : (2 * 3).divisors.filter (fun d => ¬ d ∣ 2 ∧ ¬ d ∣ 3) = {6} := by decide
  rw [hset, Finset.prod_singleton] at h1; refine ⟨h1, ?_⟩
  rw [torusKnotMilnorMonodromy_two_charpoly_eq_alternating_sum (q := 3) (by decide)]
  simp [Finset.sum_range_succ]; ring

/-- Positive Milnor monodromy witness for `(3, 4)`: `charpoly = Φ₆(X) * Φ₁₂(X)` of rank `6`. -/
private theorem milnorMonodromy_three_four_charpoly_witness :
    (torusKnotMilnorMonodromy 3 4).charpoly = cyclotomic 6 ℤ * cyclotomic 12 ℤ ∧
    Module.finrank ℤ (TorusKnotMilnorFiberH1 3 4) = 6 := by
  have h1 := torusKnotMilnorMonodromy_charpoly_eq_prod_cyclotomic (p := 3) (q := 4) (by decide)
  have hset : (3 * 4).divisors.filter (fun d => ¬ d ∣ 3 ∧ ¬ d ∣ 4) = {6, 12} := by decide
  rw [hset, Finset.prod_pair (by decide)] at h1; exact ⟨h1, by rw [torusKnotMilnorFiberH1_finrank]⟩

/-- Negative sharpness witness: coprimality is essential — for `(2, 2)`, `charpoly` has degree `1`
while `Φ₄` has degree `2`. -/
private theorem milnorMonodromy_noncoprime_cyclotomic_ne_witness :
    (torusKnotMilnorMonodromy 2 2).charpoly ≠
      ∏ d ∈ (2 * 2).divisors.filter (fun d => ¬ d ∣ 2 ∧ ¬ d ∣ 2), cyclotomic d ℤ := by
  intro heq
  have hset : (2 * 2).divisors.filter (fun d => ¬ d ∣ 2 ∧ ¬ d ∣ 2) = {4} := by decide
  rw [hset, Finset.prod_singleton] at heq; have hdeg := congrArg natDegree heq
  have hL : (torusKnotMilnorMonodromy 2 2).charpoly.natDegree = 1 := by
    rw [← LinearMap.charpoly_toMatrix _ (milnorBasisZ 2 2), Matrix.charpoly_natDegree_eq_dim]
    simp [Fintype.card_prod]
  have hR : (cyclotomic 4 ℤ).natDegree = 2 := by rw [natDegree_cyclotomic]; decide
  omega

end

end PaperLib.KnotTheory.OcneanuConwayTorus

end
