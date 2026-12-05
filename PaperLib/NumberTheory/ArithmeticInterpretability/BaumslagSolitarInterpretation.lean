module

public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import TauCeti.ModelTheory.Algebra.Group.Basic

import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity

/-!
# Injective Interpretation of the Ring `ℤ` in Metabelian Baumslag–Solitar Groups

Building on `PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar`, this module
constructs the explicit $1$-dimensional injective first-order interpretation of the ring of integers
$(\mathbb{Z}, +, \cdot, -, 0, 1)$ (`FirstOrder.Language.ring`) in the metabelian Baumslag–Solitar
group $\mathrm{BS}(1, k)$ (`BaumslagSolitarOne k`, `FirstOrder.Language.group`) over the singleton
parameter set `{BaumslagSolitarOne.b k}` for every integer `1 < k`:
1. First-order formulas over `{b k}` cutting out the cyclic centralizer domain
   `BaumslagSolitarOne.intInBS1DomainFormula` and the normal base subgroup
   `BaumslagSolitarOne.bs1BaseFormula`.
2. Elementary commutator-based exponent divisibility `BaumslagSolitarOne.bs1ExpDvdFormula`, oblong
   integer definability `BaumslagSolitarOne.bs1OblongFormula`, and the multiplication graph formula
   `BaumslagSolitarOne.bs1MulFormula`.
3. Atomic ring-operation translation `BaumslagSolitarOne.intInBS1RingFunFormula`, the explicit
   $1$-dimensional interpretation `BaumslagSolitarOne.intInBS1Interpretation` with injective
   coordinate map `BaumslagSolitarOne.injective_intInBS1Interpretation_coord`, and transitivity
   bridges from interpretability in `ℤ` to interpretability in `BaumslagSolitarOne k`.

## Main declarations

- `BaumslagSolitarOne.bParamTerm`, `BaumslagSolitarOne.powGroupTerm`,
  `BaumslagSolitarOne.bs1CommTerm`: syntactic parameter, power, and commutator terms in
  `FirstOrder.Language.group`.
- `BaumslagSolitarOne.intInBS1DomainFormula`, `BaumslagSolitarOne.bs1BaseFormula`,
  `BaumslagSolitarOne.bs1ExpDvdFormula`, `BaumslagSolitarOne.bs1OblongFormula`,
  `BaumslagSolitarOne.bs1MulFormula`: first-order formulas defining the centralizer domain, normal
  base subgroup, exponent divisibility, oblong relation, and integer multiplication in
  `BaumslagSolitarOne k` (`1 < k`).
- `BaumslagSolitarOne.intInBS1RingFunFormula`, `BaumslagSolitarOne.intInBS1Interpretation`,
  `BaumslagSolitarOne.injective_intInBS1Interpretation_coord`,
  `BaumslagSolitarOne.isInterpretableIn_int`, `BaumslagSolitarOne.interpretable_int`,
  `BaumslagSolitarOne.isInterpretableIn_of_emptyInterpretable_int`,
  `BaumslagSolitarOne.interpretable_of_interpretable_int`: explicit $1$-dimensional injective
  interpretation of `ℤ` in `BaumslagSolitarOne k` over `{BaumslagSolitarOne.b k}` and transitivity
  corollaries.
-/

@[expose] public section

section ArithmeticInterpretation

namespace BaumslagSolitarOne

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing TauCeti.Group.structureOfGroup

/-- Constant term in `Language.group[[{b k}]]` naming the parameter `b k`. -/
noncomputable def bParamTerm (k : ℕ) (α : Type*) :
    Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α :=
  (Language.group.con (⟨b k, Set.mem_singleton (b k)⟩ :
    ({b k} : Set (BaumslagSolitarOne k)))).term

/-- Definitional characterization of `BaumslagSolitarOne.bParamTerm`. -/
lemma bParamTerm_def (k : ℕ) (α : Type*) :
    bParamTerm k α =
      (Language.group.con (⟨b k, Set.mem_singleton (b k)⟩ :
        ({b k} : Set (BaumslagSolitarOne k)))).term := rfl

/-- Realizing `BaumslagSolitarOne.bParamTerm k α` evaluates to `b k`. -/
@[simp, grind =] lemma realize_bParamTerm (k : ℕ) {α : Type*} (v : α → BaumslagSolitarOne k) :
    (bParamTerm k α).realize v = b k := by simp [bParamTerm_def]

/-- Iterated group multiplication term `t ^ n` in `Language.group[[A]]`. -/
def powGroupTerm {A X : Type*} (t : Language.group[[A]].Term X) : ℕ → Language.group[[A]].Term X
  | 0 => 1
  | n + 1 => powGroupTerm t n * t

/-- The zeroth power term `powGroupTerm t 0` is the identity term `1`. -/
@[simp, grind =] lemma powGroupTerm_zero {A X : Type*} (t : Language.group[[A]].Term X) :
    powGroupTerm t 0 = 1 := rfl

/-- Successor recurrence `powGroupTerm t (n + 1) = powGroupTerm t n * t`. -/
@[simp, grind =] lemma powGroupTerm_succ {A X : Type*} (t : Language.group[[A]].Term X) (n : ℕ) :
    powGroupTerm t (n + 1) = powGroupTerm t n * t := rfl

/-- Realizing `powGroupTerm t n` in any group evaluates to `(t.realize v) ^ n`. -/
@[simp, grind =] lemma realize_powGroupTerm {G A X : Type*} [Group G]
    [(Language.constantsOn A).Structure G] (v : X → G) (t : Language.group[[A]].Term X) (n : ℕ) :
    (powGroupTerm t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero => simp [powGroupTerm]
  | succ n ih => simp [powGroupTerm, pow_succ, ih]

/-- Domain formula $x_0 b_k = b_k x_0$ over `{b k}` cutting out the centralizer
$C_{\mathrm{BS}(1, k)}(b_k) = \langle b_k \rangle$ in `BaumslagSolitarOne k`. -/
noncomputable def intInBS1DomainFormula (k : ℕ) :
    Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Formula (Fin 1) :=
  Term.equal (Term.var 0 * bParamTerm k (Fin 1)) (bParamTerm k (Fin 1) * Term.var 0)

/-- Definitional characterization of `BaumslagSolitarOne.intInBS1DomainFormula`. -/
lemma intInBS1DomainFormula_def (k : ℕ) :
    intInBS1DomainFormula k =
      Term.equal (Term.var 0 * bParamTerm k (Fin 1)) (bParamTerm k (Fin 1) * Term.var 0) := rfl

/-- For `1 < k`, a tuple `v : Fin 1 → BaumslagSolitarOne k` realizes `intInBS1DomainFormula k` if
and only if `(v 0).left = 1`. -/
@[simp, grind =]
theorem realize_intInBS1DomainFormula_iff {k : ℕ} (hk : 1 < k)
    (v : Fin 1 → BaumslagSolitarOne k) :
    (intInBS1DomainFormula k).Realize v ↔ (v 0).left = 1 := by
  rw [intInBS1DomainFormula_def, Formula.realize_equal, TauCeti.Group.realize_coeff_mul,
    TauCeti.Group.realize_coeff_mul, Term.realize_var, realize_bParamTerm]
  exact commute_b_iff_left_eq_one hk (v 0)

/-- Elements realizing `intInBS1DomainFormula k` (`1 < k`) are precisely the integer powers of
`b k`, recovered from `(v 0).right`. -/
theorem eq_b_zpow_of_realize_intInBS1DomainFormula {k : ℕ} (hk : 1 < k)
    {v : Fin 1 → BaumslagSolitarOne k} (hv : (intInBS1DomainFormula k).Realize v) :
    v 0 = (b k) ^ (Multiplicative.toAdd (v 0).right) := by
  have hl : (v 0).left = 1 := (realize_intInBS1DomainFormula_iff hk v).mp hv
  ext <;> simp [hl]

/-- Formula $b_k t b_k^{-1} = t^k$ over `{b k}` defining the normal base subgroup in
`BaumslagSolitarOne k`. -/
noncomputable def bs1BaseFormula (k : ℕ) {α : Type*}
    (t : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α) :
    Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Formula α :=
  Term.equal (bParamTerm k α * t * (bParamTerm k α)⁻¹) (powGroupTerm t k)

/-- Definitional characterization of `BaumslagSolitarOne.bs1BaseFormula`. -/
lemma bs1BaseFormula_def (k : ℕ) {α : Type*}
    (t : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α) :
    bs1BaseFormula k t =
      Term.equal (bParamTerm k α * t * (bParamTerm k α)⁻¹) (powGroupTerm t k) := rfl

/-- For `1 < k`, `bs1BaseFormula k t` holds at `v` if and only if `(t.realize v).right = 1`. -/
@[simp, grind =]
theorem realize_bs1BaseFormula_iff {k : ℕ} (hk : 1 < k) {α : Type*}
    (t : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α)
    (v : α → BaumslagSolitarOne k) :
    (bs1BaseFormula k t).Realize v ↔ (t.realize v).right = 1 := by
  rw [bs1BaseFormula_def, Formula.realize_equal, TauCeti.Group.realize_coeff_mul,
    TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_inv, realize_bParamTerm,
    realize_powGroupTerm]
  exact conj_b_eq_pow_iff_right_eq_one hk (t.realize v)

/-- Group commutator term $t_1 t_2 t_1^{-1} t_2^{-1}$ in `Language.group[[A]]`. -/
def bs1CommTerm {A α : Type*} (t₁ t₂ : Language.group[[A]].Term α) : Language.group[[A]].Term α :=
  t₁ * t₂ * t₁⁻¹ * t₂⁻¹

/-- Definitional characterization of `BaumslagSolitarOne.bs1CommTerm`. -/
lemma bs1CommTerm_def {A α : Type*} (t₁ t₂ : Language.group[[A]].Term α) :
    bs1CommTerm t₁ t₂ = t₁ * t₂ * t₁⁻¹ * t₂⁻¹ := rfl

/-- First-order formula $\psi_{\mathrm{dvd}}(t_x, t_y)$ over `{b k}` expressing exponent
divisibility on powers of `b k` via commutators with the normal base subgroup. -/
noncomputable def bs1ExpDvdFormula (k : ℕ) {α : Type*}
    (tx ty : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α) :
    Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Formula α :=
  let th : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term ((α ⊕ Unit) ⊕ Unit) :=
    Term.var (Sum.inl (Sum.inr ()))
  let tw : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term ((α ⊕ Unit) ⊕ Unit) :=
    Term.var (Sum.inr ())
  ((bs1BaseFormula k (Term.var (Sum.inr ()))).imp
    ((bs1BaseFormula k tw ⊓
      Term.equal (bs1CommTerm (ty.relabel (Sum.inl ∘ Sum.inl)) th)
        (bs1CommTerm (tx.relabel (Sum.inl ∘ Sum.inl)) tw)).iExs Unit)).iAlls Unit

/-- Definitional characterization of `BaumslagSolitarOne.bs1ExpDvdFormula`. -/
lemma bs1ExpDvdFormula_def (k : ℕ) {α : Type*}
    (tx ty : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α) :
    bs1ExpDvdFormula k tx ty =
      ((bs1BaseFormula k (Term.var (Sum.inr ()))).imp
        ((bs1BaseFormula k (Term.var (Sum.inr ())) ⊓
          Term.equal (bs1CommTerm (ty.relabel (Sum.inl ∘ Sum.inl))
            (Term.var (Sum.inl (Sum.inr ()))))
            (bs1CommTerm (tx.relabel (Sum.inl ∘ Sum.inl))
              (Term.var (Sum.inr ())))).iExs Unit)).iAlls Unit := rfl

/-- For `1 < k`, when `tx` and `ty` evaluate to `(b k) ^ m` and `(b k) ^ n`,
`bs1ExpDvdFormula k tx ty` holds at `v` if and only if `m ∣ n` in `ℤ`. -/
theorem realize_bs1ExpDvdFormula_iff {k : ℕ} (hk : 1 < k) {α : Type*}
    (tx ty : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α)
    (v : α → BaumslagSolitarOne k) {m n : ℤ}
    (hx : tx.realize v = (b k) ^ m) (hy : ty.realize v = (b k) ^ n) :
    (bs1ExpDvdFormula k tx ty).Realize v ↔ m ∣ n := by
  simp only [bs1ExpDvdFormula_def, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
    Formula.realize_inf, realize_bs1BaseFormula_iff hk, Formula.realize_equal, bs1CommTerm_def,
    TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_inv, Term.realize_relabel,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  have htx (h w : Unit → BaumslagSolitarOne k) :
      tx.realize (Sum.elim (Sum.elim v h) w ∘ (Sum.inl ∘ Sum.inl)) = (b k) ^ m := by
    simpa [Function.comp_def] using hx
  have hty (h w : Unit → BaumslagSolitarOne k) :
      ty.realize (Sum.elim (Sum.elim v h) w ∘ (Sum.inl ∘ Sum.inl)) = (b k) ^ n := by
    simpa [Function.comp_def] using hy
  simp only [htx, hty, ← scaleUnit_zpow_sub_one_dvd_iff hk]
  refine ⟨fun hall ↦ ?_, fun ⟨c, hc⟩ h hh ↦ ?_⟩
  · obtain ⟨w, hw_right, heq⟩ := hall (fun _ ↦ a k) (right_a k)
    let u : Localization.Away (k : ℤ) := Multiplicative.toAdd (w ()).left
    rw [a_def, eq_inl_of_right_eq_one hw_right, comm_b_zpow_inl k n 1, comm_b_zpow_inl k m u] at heq
    have hl := congrArg (fun g : BaumslagSolitarOne k ↦ Multiplicative.toAdd g.left) heq
    exact ⟨u, by simpa only [SemidirectProduct.left_inl, toAdd_ofAdd, mul_one] using hl⟩
  · let uh : Localization.Away (k : ℤ) := Multiplicative.toAdd (h ()).left
    refine ⟨fun _ ↦ SemidirectProduct.inl (Multiplicative.ofAdd (c * uh)),
      SemidirectProduct.right_inl _, ?_⟩
    rw [eq_inl_of_right_eq_one hh, comm_b_zpow_inl, comm_b_zpow_inl, hc, mul_assoc]

/-- First-order formula over `{b k}` defining the oblong-integer relation $w = m(m + 1)$ on powers
of `b k`. -/
noncomputable def bs1OblongFormula (k : ℕ) {α : Type*}
    (tm tw : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α) :
    Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Formula α :=
  let tb := bParamTerm k α
  let tm' : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term (α ⊕ Unit) :=
    tm.relabel Sum.inl
  let tw' : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term (α ⊕ Unit) :=
    tw.relabel Sum.inl
  let tz : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term (α ⊕ Unit) :=
    Term.var (Sum.inr ())
  bs1ExpDvdFormula k tm tw ⊓
    bs1ExpDvdFormula k (tm * tb) tw ⊓
    (((intInBS1DomainFormula k).relabel (fun _ ↦ (Sum.inr () : α ⊕ Unit))).imp
      ((bs1ExpDvdFormula k tm' tz ⊓ bs1ExpDvdFormula k (tm' * bParamTerm k (α ⊕ Unit)) tz).imp
        (bs1ExpDvdFormula k tw' tz))).iAlls Unit ⊓
    bs1ExpDvdFormula k (tm * tm * tb) (tw * tw * tw * tw * tb)

/-- Definitional characterization of `BaumslagSolitarOne.bs1OblongFormula`. -/
lemma bs1OblongFormula_def (k : ℕ) {α : Type*}
    (tm tw : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α) :
    bs1OblongFormula k tm tw =
      (bs1ExpDvdFormula k tm tw ⊓
        bs1ExpDvdFormula k (tm * bParamTerm k α) tw ⊓
        (((intInBS1DomainFormula k).relabel (fun _ ↦ (Sum.inr () : α ⊕ Unit))).imp
          ((bs1ExpDvdFormula k (tm.relabel Sum.inl) (Term.var (Sum.inr ())) ⊓
              bs1ExpDvdFormula k (tm.relabel Sum.inl * bParamTerm k (α ⊕ Unit))
                (Term.var (Sum.inr ()))).imp
            (bs1ExpDvdFormula k (tw.relabel Sum.inl)
              (Term.var (Sum.inr ()))))).iAlls Unit ⊓
        bs1ExpDvdFormula k (tm * tm * bParamTerm k α)
          (tw * tw * tw * tw * bParamTerm k α)) := rfl

/-- For `1 < k`, when `tm` and `tw` evaluate to `(b k) ^ m` and `(b k) ^ w`,
`bs1OblongFormula k tm tw` holds at `v` if and only if `w = m * (m + 1)`. -/
theorem realize_bs1OblongFormula_iff {k : ℕ} (hk : 1 < k) {α : Type*}
    (tm tw : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term α)
    (v : α → BaumslagSolitarOne k) {m w : ℤ}
    (hm : tm.realize v = (b k) ^ m) (hw : tw.realize v = (b k) ^ w) :
    (bs1OblongFormula k tm tw).Realize v ↔ w = m * (m + 1) := by
  have hm1 : (tm * bParamTerm k α).realize v = (b k) ^ (m + 1) := by simp [hm, zpow_add_one]
  have h2m1 : (tm * tm * bParamTerm k α).realize v = (b k) ^ (2 * m + 1) := by
    simp [hm, two_mul, zpow_add]
  have h4w1 : (tw * tw * tw * tw * bParamTerm k α).realize v = (b k) ^ (4 * w + 1) := by
    rw [show 4 * w + 1 = w + w + w + w + 1 by ring]; simp [hw, zpow_add, mul_assoc]
  have hin (gz : Unit → BaumslagSolitarOne k) {z : ℤ} (hgz : gz () = (b k) ^ z) :
      ((bs1ExpDvdFormula k (tm.relabel (Sum.inl : α → α ⊕ Unit)) (Term.var (Sum.inr ())) ⊓
          bs1ExpDvdFormula k (tm.relabel (Sum.inl : α → α ⊕ Unit) * bParamTerm k (α ⊕ Unit))
            (Term.var (Sum.inr ()))).imp
        (bs1ExpDvdFormula k (tw.relabel (Sum.inl : α → α ⊕ Unit))
          (Term.var (Sum.inr ())))).Realize (Sum.elim v gz) ↔
        (m ∣ z ∧ (m + 1) ∣ z → w ∣ z) := by
    have htm' : (tm.relabel (Sum.inl : α → α ⊕ Unit)).realize (Sum.elim v gz) = (b k) ^ m := by
      simpa [Term.realize_relabel] using hm
    have htw' : (tw.relabel (Sum.inl : α → α ⊕ Unit)).realize (Sum.elim v gz) = (b k) ^ w := by
      simpa [Term.realize_relabel] using hw
    have htm1' : (tm.relabel (Sum.inl : α → α ⊕ Unit) * bParamTerm k (α ⊕ Unit)).realize
        (Sum.elim v gz) = (b k) ^ (m + 1) := by simp [htm', zpow_add_one]
    have htz : (Term.var (Sum.inr ()) :
        Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term (α ⊕ Unit)).realize
        (Sum.elim v gz) = (b k) ^ z := hgz
    rw [Formula.realize_imp, Formula.realize_inf,
      realize_bs1ExpDvdFormula_iff hk _ _ _ htm' htz,
      realize_bs1ExpDvdFormula_iff hk _ _ _ htm1' htz,
      realize_bs1ExpDvdFormula_iff hk _ _ _ htw' htz]
  rw [bs1OblongFormula_def, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf,
    realize_bs1ExpDvdFormula_iff hk tm tw v hm hw,
    realize_bs1ExpDvdFormula_iff hk (tm * bParamTerm k α) tw v hm1 hw,
    realize_bs1ExpDvdFormula_iff hk _ _ v h2m1 h4w1, Formula.realize_iAlls, eq_mul_add_one_iff]
  refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, fun z hmz hm1z ↦ ?_, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, fun gz ↦ ?_⟩, h4⟩⟩
  · have hdom_z : ((intInBS1DomainFormula k).relabel (fun _ ↦ (Sum.inr () : α ⊕ Unit))).Realize
        (Sum.elim v (fun _ : Unit ↦ (b k) ^ z)) := by
      rw [Formula.realize_relabel]
      exact (realize_intInBS1DomainFormula_iff hk (fun _ ↦ (b k) ^ z)).mpr (left_b_zpow k z)
    have hall := h3 (fun _ : Unit ↦ (b k) ^ z)
    rw [Formula.realize_imp, hin (fun _ : Unit ↦ (b k) ^ z) rfl] at hall
    exact hall hdom_z ⟨hmz, hm1z⟩
  · rw [Formula.realize_imp]; intro hdom_gz
    have hdom' : (intInBS1DomainFormula k).Realize (fun _ ↦ gz ()) := by
      simpa only [Formula.realize_relabel, Function.comp_def, Sum.elim_inr] using hdom_gz
    rw [hin gz (eq_b_zpow_of_realize_intInBS1DomainFormula hk hdom')]
    exact fun ⟨hmz, hm1z⟩ ↦ h3 _ hmz hm1z

/-- First-order formula over `{b k}` defining the graph of integer multiplication on
$C_{\mathrm{BS}(1, k)}(b_k)$ via three oblong witnesses. -/
noncomputable def bs1MulFormula (k : ℕ) :
    Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Formula ((Fin 2 × Fin 1) ⊕ Fin 1) :=
  let tx' : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term
      (((Fin 2 × Fin 1) ⊕ Fin 1) ⊕ Fin 3) := Term.var (Sum.inl (Sum.inl (0, 0)))
  let ty' : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term
      (((Fin 2 × Fin 1) ⊕ Fin 1) ⊕ Fin 3) := Term.var (Sum.inl (Sum.inl (1, 0)))
  let tz' : Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term
      (((Fin 2 × Fin 1) ⊕ Fin 1) ⊕ Fin 3) := Term.var (Sum.inl (Sum.inr 0))
  let tw : Fin 3 → Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term
      (((Fin 2 × Fin 1) ⊕ Fin 1) ⊕ Fin 3) := fun i ↦ Term.var (Sum.inr i)
  ((Formula.iInf fun i : Fin 3 ↦ (intInBS1DomainFormula k).relabel (fun _ ↦ Sum.inr i)) ⊓
    bs1OblongFormula k (tx' * ty') (tw 0) ⊓
    bs1OblongFormula k tx' (tw 1) ⊓
    bs1OblongFormula k ty' (tw 2) ⊓
    Term.equal (tw 0) (tw 1 * tw 2 * tz' * tz')).iExs (Fin 3)

/-- Definitional characterization of `BaumslagSolitarOne.bs1MulFormula`. -/
lemma bs1MulFormula_def (k : ℕ) :
    bs1MulFormula k =
      ((Formula.iInf fun i : Fin 3 ↦ (intInBS1DomainFormula k).relabel (fun _ ↦ Sum.inr i)) ⊓
        bs1OblongFormula k
          (Term.var (Sum.inl (Sum.inl (0, 0))) * Term.var (Sum.inl (Sum.inl (1, 0))))
          (Term.var (Sum.inr 0)) ⊓
        bs1OblongFormula k (Term.var (Sum.inl (Sum.inl (0, 0)))) (Term.var (Sum.inr 1)) ⊓
        bs1OblongFormula k (Term.var (Sum.inl (Sum.inl (1, 0)))) (Term.var (Sum.inr 2)) ⊓
        Term.equal (Term.var (Sum.inr 0))
          (Term.var (Sum.inr 1) * Term.var (Sum.inr 2) *
            Term.var (Sum.inl (Sum.inr 0)) * Term.var (Sum.inl (Sum.inr 0)))).iExs (Fin 3) := rfl

/-- For `1 < k`, `bs1MulFormula k` realizes the graph of integer multiplication on
`intInBS1DomainFormula k`. -/
theorem realize_bs1MulFormula_iff {k : ℕ} (hk : 1 < k)
    (x : Fin 2 → {v : Fin 1 → BaumslagSolitarOne k // (intInBS1DomainFormula k).Realize v})
    (y : {v : Fin 1 → BaumslagSolitarOne k // (intInBS1DomainFormula k).Realize v}) :
    (bs1MulFormula k).Realize (Sum.elim (fun p : Fin 2 × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
      Multiplicative.toAdd ((x 0).1 0).right * Multiplicative.toAdd ((x 1).1 0).right =
        Multiplicative.toAdd (y.1 0).right := by
  let mx : ℤ := Multiplicative.toAdd ((x 0).1 0).right
  let my : ℤ := Multiplicative.toAdd ((x 1).1 0).right
  let mz : ℤ := Multiplicative.toAdd (y.1 0).right
  have hx0 : (x 0).1 0 = (b k) ^ mx := eq_b_zpow_of_realize_intInBS1DomainFormula hk (x 0).2
  have hx1 : (x 1).1 0 = (b k) ^ my := eq_b_zpow_of_realize_intInBS1DomainFormula hk (x 1).2
  have hy0 : y.1 0 = (b k) ^ mz := eq_b_zpow_of_realize_intInBS1DomainFormula hk y.2
  let v₀ := Sum.elim (fun p : Fin 2 × Fin 1 ↦ (x p.1).1 p.2) y.1
  have htx' (w : Fin 3 → BaumslagSolitarOne k) :
      (Term.var (Sum.inl (Sum.inl (0, 0))) :
        Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term _).realize
        (Sum.elim v₀ w) = (b k) ^ mx := hx0
  have hty' (w : Fin 3 → BaumslagSolitarOne k) :
      (Term.var (Sum.inl (Sum.inl (1, 0))) :
        Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term _).realize
        (Sum.elim v₀ w) = (b k) ^ my := hx1
  have hxy' (w : Fin 3 → BaumslagSolitarOne k) :
      (Term.var (Sum.inl (Sum.inl (0, 0))) * Term.var (Sum.inl (Sum.inl (1, 0))) :
        Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term _).realize
        (Sum.elim v₀ w) = (b k) ^ (mx + my) := by
    simp [htx', hty', zpow_add]
  rw [bs1MulFormula_def, Formula.realize_iExs]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hmul ↦ ?_⟩
  · rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf,
      Formula.realize_iInf] at hw
    obtain ⟨⟨⟨⟨hdom, h0⟩, h1⟩, h2⟩, heq⟩ := hw
    let mw : Fin 3 → ℤ := fun i ↦ Multiplicative.toAdd (w i).right
    have hw_eq (i : Fin 3) : w i = (b k) ^ (mw i) :=
      eq_b_zpow_of_realize_intInBS1DomainFormula hk
        (by simpa only [Formula.realize_relabel, Function.comp_def, Sum.elim_inr] using hdom i)
    have htw (i : Fin 3) : (Term.var (Sum.inr i) :
        Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term _).realize
        (Sum.elim v₀ w) = (b k) ^ (mw i) := hw_eq i
    have hm0 := (realize_bs1OblongFormula_iff hk _ _ _ (hxy' w) (htw 0)).mp h0
    have hm1 := (realize_bs1OblongFormula_iff hk _ _ _ (htx' w) (htw 1)).mp h1
    have hm2 := (realize_bs1OblongFormula_iff hk _ _ _ (hty' w) (htw 2)).mp h2
    rw [Formula.realize_equal] at heq
    simp only [TauCeti.Group.realize_coeff_mul, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      hw_eq, hy0, ← zpow_add] at heq
    have hsum : mw 0 = mw 1 + mw 2 + mz + mz := injective_b_zpow k heq
    change mx * my = mz; nlinarith
  · change mx * my = mz at hmul
    let mw : Fin 3 → ℤ := ![(mx + my) * (mx + my + 1), mx * (mx + 1), my * (my + 1)]
    let w : Fin 3 → BaumslagSolitarOne k := fun i ↦ (b k) ^ (mw i)
    have htw (i : Fin 3) : (Term.var (Sum.inr i) :
        Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Term _).realize
        (Sum.elim v₀ w) = (b k) ^ (mw i) := rfl
    refine ⟨w, ?_⟩
    rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf,
      Formula.realize_iInf]
    refine ⟨⟨⟨⟨fun i ↦ ?_, (realize_bs1OblongFormula_iff hk _ _ _ (hxy' w) (htw 0)).mpr rfl⟩,
      (realize_bs1OblongFormula_iff hk _ _ _ (htx' w) (htw 1)).mpr rfl⟩,
      (realize_bs1OblongFormula_iff hk _ _ _ (hty' w) (htw 2)).mpr rfl⟩, ?_⟩
    · rw [Formula.realize_relabel]
      exact (realize_intInBS1DomainFormula_iff hk _).mpr (left_b_zpow k (mw i))
    · rw [Formula.realize_equal]
      simp only [TauCeti.Group.realize_coeff_mul, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        w, hy0, ← zpow_add]
      congr 1
      change (mx + my) * (mx + my + 1) = mx * (mx + 1) + my * (my + 1) + mz + mz
      rw [← hmul]; ring

/-- Atomic function-graph formulas over `{b k}` translating the operations `(+, *, -, 0, 1)` of
`Language.ring` into `Language.group[[{b k}]]`. -/
noncomputable def intInBS1RingFunFormula (k : ℕ) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | _, .add =>
    Term.equal (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0))
  | _, .mul => bs1MulFormula k
  | _, .neg => Term.equal (Term.var (Sum.inl (0, 0)))⁻¹ (Term.var (Sum.inr 0))
  | _, .zero => Term.equal 1 (Term.var (Sum.inr 0))
  | _, .one => Term.equal (bParamTerm k _) (Term.var (Sum.inr 0))

/-- Graph formula of `intInBS1RingFunFormula k` for integer addition. -/
@[simp, grind =] lemma intInBS1RingFunFormula_add (k : ℕ) :
    intInBS1RingFunFormula k ringFunc.add =
      Term.equal (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0)))
        (Term.var (Sum.inr 0)) := rfl

/-- Graph formula of `intInBS1RingFunFormula k` for integer multiplication. -/
@[simp, grind =] lemma intInBS1RingFunFormula_mul (k : ℕ) :
    intInBS1RingFunFormula k ringFunc.mul = bs1MulFormula k := rfl

/-- Graph formula of `intInBS1RingFunFormula k` for additive negation. -/
@[simp, grind =] lemma intInBS1RingFunFormula_neg (k : ℕ) :
    intInBS1RingFunFormula k ringFunc.neg =
      Term.equal (Term.var (Sum.inl (0, 0)))⁻¹ (Term.var (Sum.inr 0)) := rfl

/-- Graph formula of `intInBS1RingFunFormula k` for the zero constant. -/
@[simp, grind =] lemma intInBS1RingFunFormula_zero (k : ℕ) :
    intInBS1RingFunFormula k ringFunc.zero = Term.equal 1 (Term.var (Sum.inr 0)) := rfl

/-- Graph formula of `intInBS1RingFunFormula k` for the unit constant. -/
@[simp, grind =] lemma intInBS1RingFunFormula_one (k : ℕ) :
    intInBS1RingFunFormula k ringFunc.one =
      Term.equal (bParamTerm k ((Fin 0 × Fin 1) ⊕ Fin 1)) (Term.var (Sum.inr 0)) := rfl

/-- Realization of `intInBS1RingFunFormula` agrees with the ring operations on `ℤ` via
`Multiplicative.toAdd ∘ SemidirectProduct.right`. -/
theorem realize_intInBS1RingFunFormula_iff {k : ℕ} (hk : 1 < k) {l : ℕ}
    (f : Language.ring.Functions l)
    (x : Fin l → {v : Fin 1 → BaumslagSolitarOne k // (intInBS1DomainFormula k).Realize v})
    (y : {v : Fin 1 → BaumslagSolitarOne k // (intInBS1DomainFormula k).Realize v}) :
    (intInBS1RingFunFormula k f).Realize (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
      Structure.funMap f (fun i ↦ Multiplicative.toAdd ((x i).1 0).right) =
        Multiplicative.toAdd (y.1 0).right := by
  have hy0 : y.1 0 = (b k) ^ (Multiplicative.toAdd (y.1 0).right) :=
    eq_b_zpow_of_realize_intInBS1DomainFormula hk y.2
  cases f with
  | add =>
    have hx0 := eq_b_zpow_of_realize_intInBS1DomainFormula hk (x 0).2
    have hx1 := eq_b_zpow_of_realize_intInBS1DomainFormula hk (x 1).2
    simp only [intInBS1RingFunFormula_add, Formula.realize_equal, TauCeti.Group.realize_coeff_mul,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, FirstOrder.Ring.CompatibleRing.funMap_add]
    conv_lhs => rw [hx0, hx1, hy0, ← zpow_add]
    exact (injective_b_zpow k).eq_iff
  | mul =>
    simpa only [intInBS1RingFunFormula_mul, FirstOrder.Ring.CompatibleRing.funMap_mul] using
      realize_bs1MulFormula_iff hk x y
  | neg =>
    have hx0 := eq_b_zpow_of_realize_intInBS1DomainFormula hk (x 0).2
    simp only [intInBS1RingFunFormula_neg, Formula.realize_equal, TauCeti.Group.realize_coeff_inv,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, FirstOrder.Ring.CompatibleRing.funMap_neg]
    conv_lhs => rw [hx0, hy0, ← zpow_neg]
    exact (injective_b_zpow k).eq_iff
  | zero =>
    simp only [intInBS1RingFunFormula_zero, Formula.realize_equal, TauCeti.Group.realize_coeff_one,
      Term.realize_var, Sum.elim_inr, FirstOrder.Ring.CompatibleRing.funMap_zero]
    conv_lhs => rw [hy0, ← zpow_zero (b k)]
    exact (injective_b_zpow k).eq_iff
  | one =>
    simp only [intInBS1RingFunFormula_one, Formula.realize_equal, realize_bParamTerm,
      Term.realize_var, Sum.elim_inr, FirstOrder.Ring.CompatibleRing.funMap_one]
    conv_lhs => rw [hy0]
    exact ⟨fun h ↦ injective_b_zpow k ((zpow_one (b k)).trans h),
      fun h ↦ by rw [← h, zpow_one]⟩

/-- The right-factor coordinate map on `intInBS1DomainFormula` is surjective onto `ℤ`. -/
theorem surjective_intInBS1Coord {k : ℕ} (hk : 1 < k) :
    Function.Surjective
      (fun x : {v : Fin 1 → BaumslagSolitarOne k // (intInBS1DomainFormula k).Realize v} ↦
        Multiplicative.toAdd (x.1 0).right) := fun m ↦
  ⟨⟨fun _ ↦ (b k) ^ m, (realize_intInBS1DomainFormula_iff hk _).mpr (left_b_zpow k m)⟩, by simp⟩

private lemma injective_bs1Coord {k : ℕ} (hk : 1 < k) :
    Function.Injective
      (fun x : {v : Fin 1 → BaumslagSolitarOne k // (intInBS1DomainFormula k).Realize v} ↦
        Multiplicative.toAdd (x.1 0).right) := by
  intro x y hxy; dsimp only at hxy
  apply Subtype.ext; funext i; rw [Subsingleton.elim i 0]
  rw [eq_b_zpow_of_realize_intInBS1DomainFormula hk x.2,
    eq_b_zpow_of_realize_intInBS1DomainFormula hk y.2, hxy]

/-- Equality on `Fin 1` characterizes equality of right-factor coordinates on
`intInBS1DomainFormula`. -/
theorem realize_intInBS1EquivFormula_iff {k : ℕ} (hk : 1 < k)
    (x y : {v : Fin 1 → BaumslagSolitarOne k // (intInBS1DomainFormula k).Realize v}) :
    (Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))) :
      Language.group[[({b k} : Set (BaumslagSolitarOne k))]].Formula (Fin 1 ⊕ Fin 1)).Realize
      (Sum.elim x.1 y.1) ↔
      Multiplicative.toAdd (x.1 0).right = Multiplicative.toAdd (y.1 0).right := by
  rw [Formula.realize_equal, Term.realize_var, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h ↦ congrArg (fun g : BaumslagSolitarOne k ↦ Multiplicative.toAdd g.right) h,
    fun h ↦ congrFun (congrArg Subtype.val (injective_bs1Coord hk h)) 0⟩

/-- Explicit $1$-dimensional injective first-order interpretation of the ring of integers
`(ℤ, +, *, -, 0, 1)` in `BaumslagSolitarOne k` (`1 < k`) over the singleton parameter set
`{BaumslagSolitarOne.b k}`. -/
noncomputable def intInBS1Interpretation {k : ℕ} (hk : 1 < k) :
    Interpretation Language.ring ℤ Language.group (BaumslagSolitarOne k)
      ({b k} : Set (BaumslagSolitarOne k)) :=
  Interpretation.ofAtomic 1 (intInBS1DomainFormula k)
    (Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))))
    (fun x ↦ Multiplicative.toAdd (x.1 0).right)
    (surjective_intInBS1Coord hk)
    (realize_intInBS1EquivFormula_iff hk)
    (intInBS1RingFunFormula k)
    (realize_intInBS1RingFunFormula_iff hk)
    (fun R ↦ Empty.elim R)
    (fun R ↦ Empty.elim R)

/-- Definitional characterization of `BaumslagSolitarOne.intInBS1Interpretation`. -/
lemma intInBS1Interpretation_def {k : ℕ} (hk : 1 < k) :
    intInBS1Interpretation hk =
      Interpretation.ofAtomic 1 (intInBS1DomainFormula k)
        (Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))))
        (fun x ↦ Multiplicative.toAdd (x.1 0).right)
        (surjective_intInBS1Coord hk)
        (realize_intInBS1EquivFormula_iff hk)
        (intInBS1RingFunFormula k)
        (realize_intInBS1RingFunFormula_iff hk)
        (fun R ↦ Empty.elim R)
        (fun R ↦ Empty.elim R) := rfl

/-- The interpretation `intInBS1Interpretation hk` has dimension `1`. -/
@[simp, grind =] lemma intInBS1Interpretation_dim {k : ℕ} (hk : 1 < k) :
    (intInBS1Interpretation hk).dim = 1 := rfl

/-- The domain formula of `intInBS1Interpretation hk` is `intInBS1DomainFormula k`. -/
@[simp, grind =] lemma intInBS1Interpretation_domainFormula {k : ℕ} (hk : 1 < k) :
    (intInBS1Interpretation hk).domainFormula = intInBS1DomainFormula k := rfl

/-- The equivalence formula of `intInBS1Interpretation hk` is literal equality on `Fin 1`. -/
@[simp, grind =] lemma intInBS1Interpretation_equivFormula {k : ℕ} (hk : 1 < k) :
    (intInBS1Interpretation hk).equivFormula =
      Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))) := rfl

/-- The coordinate map of `intInBS1Interpretation hk` extracts the right-factor integer exponent. -/
@[simp, grind =] lemma intInBS1Interpretation_coord {k : ℕ} (hk : 1 < k)
    (x : {v : Fin 1 → BaumslagSolitarOne k // (intInBS1DomainFormula k).Realize v}) :
    (intInBS1Interpretation hk).coord x = Multiplicative.toAdd (x.1 0).right := rfl

/-- The coordinate map of `BaumslagSolitarOne.intInBS1Interpretation hk` is injective (no quotient
is needed). -/
theorem injective_intInBS1Interpretation_coord {k : ℕ} (hk : 1 < k) :
    Function.Injective (intInBS1Interpretation hk).coord :=
  injective_bs1Coord hk

/-- For `1 < k`, `(Language.ring, ℤ)` is first-order interpretable in `BaumslagSolitarOne k` over
`{BaumslagSolitarOne.b k}`. -/
theorem isInterpretableIn_int {k : ℕ} (hk : 1 < k) :
    IsInterpretableIn Language.ring ℤ Language.group (BaumslagSolitarOne k)
      ({b k} : Set (BaumslagSolitarOne k)) :=
  ⟨intInBS1Interpretation hk⟩

/-- For `1 < k`, `(Language.ring, ℤ)` is first-order interpretable with parameters in
`BaumslagSolitarOne k`. -/
theorem interpretable_int {k : ℕ} (hk : 1 < k) :
    Interpretable Language.ring ℤ Language.group (BaumslagSolitarOne k) :=
  Interpretable.of_isInterpretableIn (isInterpretableIn_int hk)

/-- Any structure `M` that is parameter-freely interpretable in `(Language.ring, ℤ)` is
interpretable in `BaumslagSolitarOne k` (`1 < k`) over `{BaumslagSolitarOne.b k}`. -/
theorem isInterpretableIn_of_emptyInterpretable_int.{u₁, v₁, w₁} {L : Language.{u₁, v₁}}
    {M : Type w₁} [L.Structure M] {k : ℕ} (hk : 1 < k)
    (hM : EmptyInterpretable L M Language.ring ℤ) :
    IsInterpretableIn L M Language.group (BaumslagSolitarOne k)
      ({b k} : Set (BaumslagSolitarOne k)) :=
  IsInterpretableIn.of_emptyInterpretable_left hM (isInterpretableIn_int hk)

/-- Any structure `M` that is interpretable with parameters in `(Language.ring, ℤ)` is
interpretable with parameters in `BaumslagSolitarOne k` (`1 < k`). -/
theorem interpretable_of_interpretable_int.{u₁, v₁, w₁} {L : Language.{u₁, v₁}}
    {M : Type w₁} [L.Structure M] {k : ℕ} (hk : 1 < k)
    (hM : Interpretable L M Language.ring ℤ) :
    Interpretable L M Language.group (BaumslagSolitarOne k) :=
  Interpretable.trans hM (interpretable_int hk)

end BaumslagSolitarOne

end ArithmeticInterpretation
