module

public import PaperLib.Algebra.Quandle.ColoringQuiver
public import PaperLib.Algebra.Quandle.FreeQuandle
public import PaperLib.GroupTheory.Braid.HurwitzAction.Basic
public import TauCeti.KnotTheory.Markov.Basic

/-!
# Artin Braid Quandle Automorphisms, Closed-Braid Fundamental Quandles, and Markov Invariance

Constructs the Artin right braid action on rack tuples, lifts it to `TauCeti.BraidGroup n →*
(FreeQuandle (Fin n) ≃◃ FreeQuandle (Fin n))`, defines `PaperLib.Quandle.BraidClosure` and
`PaperLib.Quandle.MarkovFundamental`, and proves Markov invariance of fundamental quandles and
Cho--Nelson coloring quivers under standard Lean axioms.

## Main declarations
- `PaperLib.Rack.braidGenFun`, `PaperLib.Rack.braidGenInvFun`, `PaperLib.Rack.braidGenPerm`,
  `PaperLib.Rack.braidRightHom`, `PaperLib.Rack.braidAct`: Artin crossing operators, right braid
  action, and Hurwitz compatibility.
- `PaperLib.FreeQuandle.braidGenAut`, `PaperLib.FreeQuandle.braidAut`,
  `PaperLib.FreeQuandle.braidClosureSetoid`: Artin automorphism representation on
  `FreeQuandle (Fin n)` and closing rack congruence.
- `PaperLib.Quandle.BraidClosure`, `PaperLib.Quandle.MarkovFundamental`,
  `PaperLib.Quandle.not_markovEquiv_trefoil_unknot`: closed-braid fundamental quandle, universal
  coloring equivalence, Markov invariance, and Fox 3-coloring separation of the trefoil from the
  unknot.
-/

public section
open scoped Quandles

namespace PaperLib

namespace Rack
open TauCeti (BraidGroup BraidWord)
open TauCeti.BraidGroup (sigma strand strandSucc strandIncl)

section BraidTupleAction
variable {n : ℕ} {R : Type*} [Rack R]

/-- Forward elementary Artin crossing operator on `Fin n → R`. -/
def braidGenFun (i : Fin (n - 1)) (t : Fin n → R) : Fin n → R := fun k ↦
  if k = strand i then t (strand i) ◃ t (strandSucc i)
  else if k = strandSucc i then t (strand i) else t k

theorem braidGenFun_def (i : Fin (n - 1)) (t : Fin n → R) (k : Fin n) :
    braidGenFun i t k = if k = strand i then t (strand i) ◃ t (strandSucc i)
      else if k = strandSucc i then t (strand i) else t k := (rfl)

@[simp, grind =] theorem braidGenFun_strand (i : Fin (n - 1)) (t : Fin n → R) :
    braidGenFun i t (strand i) = t (strand i) ◃ t (strandSucc i) := by simp [braidGenFun_def]

@[simp, grind =] theorem braidGenFun_strandSucc (i : Fin (n - 1)) (t : Fin n → R) :
    braidGenFun i t (strandSucc i) = t (strand i) := by
  simp [braidGenFun_def, (TauCeti.BraidGroup.strand_ne_strandSucc i).symm]

/-- `PaperLib.Rack.braidGenFun i` fixes every coordinate distinct from `strand i` and
`strandSucc i`. -/
theorem braidGenFun_of_ne (i : Fin (n - 1)) (t : Fin n → R) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) : braidGenFun i t k = t k := by
  simp [braidGenFun_def, hk₁, hk₂]

/-- Inverse elementary Artin crossing operator on `Fin n → R`. -/
def braidGenInvFun (i : Fin (n - 1)) (t : Fin n → R) : Fin n → R := fun k ↦
  if k = strand i then t (strandSucc i)
  else if k = strandSucc i then t (strandSucc i) ◃⁻¹ t (strand i) else t k

theorem braidGenInvFun_def (i : Fin (n - 1)) (t : Fin n → R) (k : Fin n) :
    braidGenInvFun i t k = if k = strand i then t (strandSucc i)
      else if k = strandSucc i then t (strandSucc i) ◃⁻¹ t (strand i) else t k := (rfl)

@[simp, grind =] theorem braidGenInvFun_strand (i : Fin (n - 1)) (t : Fin n → R) :
    braidGenInvFun i t (strand i) = t (strandSucc i) := by simp [braidGenInvFun_def]

@[simp, grind =] theorem braidGenInvFun_strandSucc (i : Fin (n - 1)) (t : Fin n → R) :
    braidGenInvFun i t (strandSucc i) = t (strandSucc i) ◃⁻¹ t (strand i) := by
  simp [braidGenInvFun_def, (TauCeti.BraidGroup.strand_ne_strandSucc i).symm]

/-- `PaperLib.Rack.braidGenInvFun i` fixes every coordinate distinct from `strand i` and
`strandSucc i`. -/
theorem braidGenInvFun_of_ne (i : Fin (n - 1)) (t : Fin n → R) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) : braidGenInvFun i t k = t k := by
  simp [braidGenInvFun_def, hk₁, hk₂]

@[simp, grind =] theorem braidGenInvFun_braidGenFun (i : Fin (n - 1)) (t : Fin n → R) :
    braidGenInvFun i (braidGenFun i t) = t := by
  have hne := TauCeti.BraidGroup.strand_ne_strandSucc i
  ext k; simp only [braidGenInvFun_def, braidGenFun_def]; split_ifs <;> simp_all

@[simp, grind =] theorem braidGenFun_braidGenInvFun (i : Fin (n - 1)) (t : Fin n → R) :
    braidGenFun i (braidGenInvFun i t) = t := by
  have hne := TauCeti.BraidGroup.strand_ne_strandSucc i
  ext k; simp only [braidGenFun_def, braidGenInvFun_def]; split_ifs <;> simp_all

/-- The `i`-th elementary Artin rack operator bundled in `Equiv.Perm (Fin n → R)`. -/
def braidGenPerm (i : Fin (n - 1)) : Equiv.Perm (Fin n → R) :=
  ⟨braidGenFun i, braidGenInvFun i, braidGenInvFun_braidGenFun i, braidGenFun_braidGenInvFun i⟩

@[simp, grind =] theorem braidGenPerm_apply (i : Fin (n - 1)) (t : Fin n → R) :
    braidGenPerm i t = braidGenFun i t := (rfl)

@[simp, grind =] theorem braidGenPerm_symm_apply (i : Fin (n - 1)) (t : Fin n → R) :
    (braidGenPerm i).symm t = braidGenInvFun i t := (rfl)

/-- Elementary Artin rack operators on disjoint pairs of adjacent strands commute. -/
theorem braidGenPerm_mul_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    braidGenPerm (R := R) i * braidGenPerm j = braidGenPerm (R := R) j * braidGenPerm i := by
  have hnod := TauCeti.BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    and_true, not_or] at hnod
  rcases hnod with ⟨⟨hii, hil_jl, hil_jr⟩, ⟨hir_jl, hir_jr⟩, hjj, _⟩
  ext t k; simp only [Equiv.Perm.mul_apply, braidGenPerm_apply, braidGenFun_def]
  split_ifs <;> simp_all

/-- Adjacent elementary Artin rack operators satisfy the Artin braid relation. -/
theorem braidGenPerm_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    braidGenPerm (R := R) i * braidGenPerm j * braidGenPerm i =
      braidGenPerm (R := R) j * braidGenPerm i * braidGenPerm j := by
  suffices hf : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      braidGenPerm (R := R) i * braidGenPerm j * braidGenPerm i =
        braidGenPerm (R := R) j * braidGenPerm i * braidGenPerm j from
    h.elim hf fun h' ↦ (hf h').symm
  intro i j hij
  have hij_ne : i ≠ j := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hmid := (TauCeti.BraidGroup.strand_eq_strandSucc_of_succ hij).symm
  have hii := TauCeti.BraidGroup.strand_ne_strandSucc i
  have hil_jr := TauCeti.BraidGroup.strand_ne_strandSucc_of_succ hij
  have hir_jr := TauCeti.BraidGroup.strandSucc_ne_strandSucc hij_ne
  ext t k; simp only [Equiv.Perm.mul_apply, braidGenPerm_apply, braidGenFun_def, ← hmid]
  split_ifs <;> first | (simp_all; done) | (subst_vars; exact Shelf.self_distrib.symm)

variable (n R) in
/-- Group homomorphism `BraidGroup n →* (Equiv.Perm (Fin n → R))ᵐᵒᵖ` for the right action. -/
def braidRightHom : BraidGroup n →* (Equiv.Perm (Fin n → R))ᵐᵒᵖ :=
  TauCeti.BraidGroup.lift (fun i ↦ MulOpposite.op (braidGenPerm i))
    (fun h ↦ by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, braidGenPerm_mul_comm h])
    (fun h ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← mul_assoc, ← mul_assoc, braidGenPerm_braid h])

@[simp, grind =] theorem braidRightHom_sigma (i : Fin (n - 1)) :
    braidRightHom n R (sigma i) = MulOpposite.op (braidGenPerm i) :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- Top-to-bottom right Artin action of `b : TauCeti.BraidGroup n` on `t : Fin n → R`. -/
def braidAct (b : BraidGroup n) (t : Fin n → R) : Fin n → R :=
  (MulOpposite.unop (braidRightHom n R b)) t

theorem braidAct_def (b : BraidGroup n) (t : Fin n → R) :
    braidAct b t = (MulOpposite.unop (braidRightHom n R b)) t := (rfl)

@[simp, grind =] theorem braidAct_one (t : Fin n → R) : braidAct (1 : BraidGroup n) t = t := by
  simp [braidAct_def]

@[simp, grind =] theorem braidAct_mul (b₁ b₂ : BraidGroup n) (t : Fin n → R) :
    braidAct (b₁ * b₂) t = braidAct b₂ (braidAct b₁ t) := by simp [braidAct_def]

@[simp, grind =] theorem braidAct_sigma (i : Fin (n - 1)) (t : Fin n → R) :
    braidAct (sigma i) t = braidGenFun i t := by simp [braidAct_def]

@[simp, grind =] theorem braidAct_inv_sigma (i : Fin (n - 1)) (t : Fin n → R) :
    braidAct (sigma i)⁻¹ t = braidGenInvFun i t := by simp [braidAct_def, Equiv.Perm.inv_def]

@[simp, grind =] theorem braidAct_inv_braidAct (b : BraidGroup n) (t : Fin n → R) :
    braidAct b⁻¹ (braidAct b t) = t := by rw [← braidAct_mul, mul_inv_cancel, braidAct_one]

@[simp, grind =] theorem braidAct_braidAct_inv (b : BraidGroup n) (t : Fin n → R) :
    braidAct b (braidAct b⁻¹ t) = t := by rw [← braidAct_mul, inv_mul_cancel, braidAct_one]

/-- Acting by `b ^ m` iterates `PaperLib.Rack.braidAct b` `m` times. -/
theorem braidAct_pow (b : BraidGroup n) (m : ℕ) (t : Fin n → R) :
    braidAct (b ^ m) t = (braidAct b)^[m] t := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, braidAct_mul, ih, Function.iterate_succ_apply']
end BraidTupleAction

section BraidActEquivariance
variable {n : ℕ}
private theorem comp_braidGenFun {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (φ : R₁ →◃ R₂)
    (i : Fin (n - 1)) (t : Fin n → R₁) : φ ∘ braidGenFun i t = braidGenFun i (φ ∘ t) := by
  ext k; simp only [Function.comp_apply, braidGenFun_def]; split_ifs <;> simp [φ.map_act]

private theorem comp_braidGenInvFun {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (φ : R₁ →◃ R₂)
    (i : Fin (n - 1)) (t : Fin n → R₁) : φ ∘ braidGenInvFun i t = braidGenInvFun i (φ ∘ t) := by
  ext k; simp only [Function.comp_apply, braidGenInvFun_def]; split_ifs <;> simp

/-- Postcomposition with a shelf homomorphism between racks commutes with `PaperLib.Rack.braidAct`.
-/
theorem comp_braidAct {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (φ : R₁ →◃ R₂)
    (b : BraidGroup n) (t : Fin n → R₁) : φ ∘ braidAct b t = braidAct b (φ ∘ t) := by
  revert t; induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i => intro t; simp [comp_braidGenFun]
  | one => intro t; simp
  | mul b₁ b₂ ih₁ ih₂ => intro t; rw [braidAct_mul, braidAct_mul, ih₂, ih₁]
  | inv b ih =>
    intro t; have h := ih (braidAct b⁻¹ t); rw [braidAct_braidAct_inv] at h
    rw [h, braidAct_inv_braidAct]

@[simp, grind =] theorem map_braidAct_apply {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (φ : R₁ →◃ R₂) (b : BraidGroup n) (t : Fin n → R₁) (k : Fin n) :
    φ (braidAct b t k) = braidAct b (φ ∘ t) k := congrFun (comp_braidAct φ b t) k

/-- Every constant tuple in a quandle `Q` is fixed by `PaperLib.Rack.braidAct`. -/
@[simp] theorem braidAct_const {Q : Type*} [Quandle Q] (b : BraidGroup n) (q : Q) :
    braidAct b (fun _ : Fin n ↦ q) = fun _ ↦ q := by
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i =>
    ext k; simp only [braidGenFun_def, braidAct_sigma]; split_ifs <;> simp [_root_.Quandle.fix]
  | one => simp
  | mul b₁ b₂ ih₁ ih₂ => rw [braidAct_mul, ih₁, ih₂]
  | inv b ih => exact (congrArg (braidAct b⁻¹) ih.symm).trans (braidAct_inv_braidAct b _)

private theorem braidGenFun_castSucc_snoc {R : Type*} [Rack R] (i : Fin n)
    (t : Fin (n + 1) → R) (r : R) :
    braidGenFun (n := n + 2) i.castSucc (Fin.snoc t r) =
      Fin.snoc (braidGenFun (n := n + 1) i t) r := by
  ext k; refine Fin.lastCases ?_ (fun m ↦ ?_) k <;>
    simp [braidGenFun_def, TauCeti.BraidGroup.strand_castSucc,
      TauCeti.BraidGroup.strandSucc_castSucc, (Fin.castSucc_ne_last _).symm]

/-- `strandIncl b` acts on `Fin.snoc t r` by applying `b` to `t` and fixing `r`. -/
@[simp, grind =] theorem braidAct_strandIncl_snoc {R : Type*} [Rack R]
    (b : BraidGroup (n + 1)) (t : Fin (n + 1) → R) (r : R) :
    braidAct (strandIncl b) (Fin.snoc t r) = Fin.snoc (braidAct b t) r := by
  revert t; induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i =>
    intro t; rw [TauCeti.BraidGroup.strandIncl_sigma, braidAct_sigma, braidAct_sigma,
      braidGenFun_castSucc_snoc]
  | one => intro t; simp
  | mul b₁ b₂ ih₁ ih₂ => intro t; rw [map_mul, braidAct_mul, braidAct_mul, ih₁, ih₂]
  | inv b ih =>
    intro t; rw [map_inv, ← braidAct_inv_braidAct (strandIncl b) (Fin.snoc (braidAct b⁻¹ t) r)]
    congr 1; rw [ih, braidAct_braidAct_inv]

/-- On `Quandle.Conj G`, `PaperLib.Rack.braidGenFun` agrees with
`PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzGenFun`. -/
theorem braidGenFun_conj {G : Type*} [Group G] (i : Fin (n - 1))
    (t : Fin n → _root_.Quandle.Conj G) :
    braidGenFun i t = PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzGenFun (G := G) i t := by
  ext k
  simp only [braidGenFun_def, PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzGenFun_def,
    _root_.Quandle.conj_act_eq_conj]

private theorem braidGenInvFun_conj {G : Type*} [Group G] (i : Fin (n - 1))
    (t : Fin n → _root_.Quandle.Conj G) :
    braidGenInvFun i t =
      PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzGenInvFun (G := G) i t := by
  ext k
  simp only [braidGenInvFun_def, PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzGenInvFun_def,
    _root_.Quandle.conj_invAct_eq]

/-- On `Quandle.Conj G`, `PaperLib.Rack.braidAct` along `TauCeti.BraidWord.toBraid w.reverse`
coincides with the left Hurwitz action
`PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n G w.toBraid`. -/
theorem braidAct_toBraid_reverse_conj {G : Type*} [Group G] (w : BraidWord n)
    (t : Fin n → _root_.Quandle.Conj G) :
    braidAct (R := _root_.Quandle.Conj G) (TauCeti.BraidWord.toBraid w.reverse) t =
      PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n G w.toBraid t := by
  induction w with
  | nil => simp [TauCeti.BraidWord.toBraid_nil]
  | cons x u ih =>
    rw [List.reverse_cons, TauCeti.BraidWord.toBraid_append, TauCeti.BraidWord.toBraid_cons,
      TauCeti.BraidWord.toBraid_cons, TauCeti.BraidWord.toBraid_nil, mul_one, braidAct_mul,
      map_mul, Equiv.Perm.mul_apply, ih]
    rcases Int.units_eq_one_or x.2 with hx | hx <;>
      simp [hx, braidGenFun_conj, braidGenInvFun_conj]
end BraidActEquivariance
end Rack

namespace FreeQuandle
open _root_.FreeQuandle
open TauCeti (BraidGroup)
open TauCeti.BraidGroup (sigma)
section ArtinRepresentation
variable {n : ℕ}
private theorem shelfEquiv_eq_of_of {e₁ e₂ : FreeQuandle (Fin n) ≃◃ FreeQuandle (Fin n)}
    (h : ∀ k, e₁ (of k) = e₂ (of k)) : e₁ = e₂ :=
  ShelfEquiv.ext fun q ↦ DFunLike.congr_fun (hom_ext h : e₁.toShelfHom = e₂.toShelfHom) q

/-- Elementary Artin quandle automorphism of `FreeQuandle (Fin n)`. -/
def braidGenAut (i : Fin (n - 1)) : FreeQuandle (Fin n) ≃◃ FreeQuandle (Fin n) where
  toFun := lift (Rack.braidGenFun i of)
  invFun := lift (Rack.braidGenInvFun i of)
  left_inv q := DFunLike.congr_fun (hom_ext fun k ↦ by
    have h := congrFun (Rack.comp_braidGenFun (lift (Rack.braidGenInvFun i of)) i of) k
    simpa [Function.comp_def] using h :
    (lift (Rack.braidGenInvFun i of)).comp (lift (Rack.braidGenFun i of)) = .id _) q
  right_inv q := DFunLike.congr_fun (hom_ext fun k ↦ by
    have h := congrFun (Rack.comp_braidGenInvFun (lift (Rack.braidGenFun i of)) i of) k
    simpa [Function.comp_def] using h :
    (lift (Rack.braidGenFun i of)).comp (lift (Rack.braidGenInvFun i of)) = .id _) q
  map_act' := (lift (Rack.braidGenFun i of)).map_act

@[simp, grind =] theorem braidGenAut_of (i : Fin (n - 1)) (k : Fin n) :
    braidGenAut i (of k) = Rack.braidGenFun i of k := lift_of (Rack.braidGenFun i of) k

@[simp, grind =] theorem braidGenAut_symm_of (i : Fin (n - 1)) (k : Fin n) :
    (braidGenAut i).symm (of k) = Rack.braidGenInvFun i of k :=
  lift_of (Rack.braidGenInvFun i of) k

private theorem map_braidGenAut_of {R : Type*} [Rack R] (φ : FreeQuandle (Fin n) →◃ R)
    (i : Fin (n - 1)) (k : Fin n) : φ (braidGenAut i (of k)) = Rack.braidGenFun i (φ ∘ of) k := by
  rw [braidGenAut_of, ← Rack.braidAct_sigma, ← Rack.braidAct_sigma, Rack.map_braidAct_apply]

/-- Distant elementary Artin quandle automorphisms of `FreeQuandle (Fin n)` commute. -/
theorem braidGenAut_mul_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    braidGenAut (n := n) i * braidGenAut j = braidGenAut j * braidGenAut i :=
  shelfEquiv_eq_of_of fun k ↦ by
    change (braidGenAut i).toShelfHom (braidGenAut j (of k)) =
      (braidGenAut j).toShelfHom (braidGenAut i (of k))
    rw [map_braidGenAut_of, map_braidGenAut_of]
    have hcomm := congrFun (Equiv.congr_fun (Rack.braidGenPerm_mul_comm h.symm) of) k
    simpa [Function.comp_def] using hcomm

/-- Adjacent elementary Artin quandle automorphisms satisfy the Artin braid relation. -/
theorem braidGenAut_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    braidGenAut (n := n) i * braidGenAut j * braidGenAut i =
      braidGenAut j * braidGenAut i * braidGenAut j :=
  shelfEquiv_eq_of_of fun k ↦ by
    have hij : ⇑(braidGenAut (n := n) i * braidGenAut j).toShelfHom ∘ of =
        Rack.braidGenFun j (Rack.braidGenFun i of) := funext fun m ↦ by
      simpa [Function.comp_def] using map_braidGenAut_of (braidGenAut i).toShelfHom j m
    have hji : ⇑(braidGenAut (n := n) j * braidGenAut i).toShelfHom ∘ of =
        Rack.braidGenFun i (Rack.braidGenFun j of) := funext fun m ↦ by
      simpa [Function.comp_def] using map_braidGenAut_of (braidGenAut j).toShelfHom i m
    change (braidGenAut i * braidGenAut j).toShelfHom (braidGenAut i (of k)) =
      (braidGenAut j * braidGenAut i).toShelfHom (braidGenAut j (of k))
    rw [map_braidGenAut_of, map_braidGenAut_of, hij, hji]
    exact congrFun (Equiv.congr_fun (Rack.braidGenPerm_braid h) of) k

variable (n) in
/-- Artin quandle automorphism representation `BraidGroup n →* (FreeQuandle (Fin n) ≃◃
FreeQuandle (Fin n))` sending `sigma i` to `PaperLib.FreeQuandle.braidGenAut i`. -/
def braidAut : BraidGroup n →* (FreeQuandle (Fin n) ≃◃ FreeQuandle (Fin n)) :=
  TauCeti.BraidGroup.lift braidGenAut braidGenAut_mul_comm braidGenAut_braid

@[simp, grind =] theorem braidAut_sigma (i : Fin (n - 1)) :
    braidAut n (sigma i) = braidGenAut i :=
  TauCeti.BraidGroup.lift_sigma braidGenAut braidGenAut_mul_comm braidGenAut_braid i

/-- Contravariant compatibility between `PaperLib.FreeQuandle.braidAut` and
`PaperLib.Rack.braidAct`. -/
@[simp, grind =] theorem map_braidAut_of {Q : Type*} [Quandle Q]
    (φ : FreeQuandle (Fin n) →◃ Q) (b : BraidGroup n) (k : Fin n) :
    φ (braidAut n b (of k)) = Rack.braidAct b (φ ∘ of) k := by
  induction b using TauCeti.BraidGroup.sigma_induction_on generalizing Q k with
  | sigma i => rw [braidAut_sigma, Rack.braidAct_sigma, map_braidGenAut_of]
  | one => rw [map_one, ShelfEquiv.one_apply, Rack.braidAct_one, Function.comp_apply]
  | mul b₁ b₂ ih₁ ih₂ =>
    rw [map_mul, ShelfEquiv.mul_apply, Rack.braidAct_mul]
    have hfun : (φ.comp (braidAut n b₁).toShelfHom) ∘ of = Rack.braidAct b₁ (φ ∘ of) :=
      funext fun m ↦ ih₁ φ m
    simpa only [ShelfHom.comp_apply, ShelfEquiv.coe_toShelfHom, hfun] using
      ih₂ (φ.comp (braidAut n b₁).toShelfHom) k
  | inv b ih =>
    have hact : Rack.braidAct b (fun m : Fin n ↦ φ (braidAut n b⁻¹ (of m))) = φ ∘ of :=
      funext fun m ↦ (ih (φ.comp (braidAut n b⁻¹).toShelfHom) m).symm.trans (by
        simp only [Function.comp_apply, ShelfHom.comp_apply, ShelfEquiv.coe_toShelfHom,
          ← ShelfEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, ShelfEquiv.one_apply])
    exact congrFun ((Rack.braidAct_inv_braidAct b _).symm.trans (congrArg _ hact)) k

/-- On generators `of`, `braidAut n b (of k)` equals `PaperLib.Rack.braidAct b of k`. -/
theorem braidAut_of (b : BraidGroup n) (k : Fin n) :
    braidAut n b (of k) = Rack.braidAct b of k :=
  map_braidAut_of (ShelfHom.id (FreeQuandle (Fin n))) b k

/-- Closed-braid rack congruence on `FreeQuandle (Fin n)`. -/
def braidClosureSetoid (b : BraidGroup n) : Setoid (FreeQuandle (Fin n)) :=
  _root_.Rack.congrGen fun u v ↦ ∃ k : Fin n, u = braidAut n b (of k) ∧ v = of k

/-- `PaperLib.FreeQuandle.braidClosureSetoid b` is a rack congruence on `FreeQuandle (Fin n)`. -/
instance instIsCongruenceBraidClosureSetoid (b : BraidGroup n) :
    _root_.Rack.IsCongruence (braidClosureSetoid b) := _root_.Rack.instIsCongruenceCongrGen _

/-- Every closing relation `(braidAut n b (of k), of k)` holds in `braidClosureSetoid b`. -/
theorem braidClosureSetoid_rel_braidAut_of (b : BraidGroup n) (k : Fin n) :
    braidClosureSetoid b (braidAut n b (of k)) (of k) := _root_.Rack.congrGen_of ⟨k, rfl, rfl⟩
end ArtinRepresentation
end FreeQuandle

namespace Quandle
open _root_.Quandle
open TauCeti (BraidGroup MarkovBraid IsMarkovMove MarkovEquiv)
open TauCeti.BraidGroup (sigma strand strandSucc strandIncl)

/-- Joyce--Fenn--Rourke fundamental quandle of the closure of an `n`-strand braid `b`. -/
@[expose] def BraidClosure {n : ℕ} (b : BraidGroup n) : Type :=
  Quotient (FreeQuandle.braidClosureSetoid b)

private def equivOfHomEquiv {Q₁ Q₂ : Type} [Quandle Q₁] [Quandle Q₂]
    (E : ∀ (Z : Type) [Quandle Z], (Q₁ →◃ Z) ≃ (Q₂ →◃ Z))
    (hnat : ∀ {Z₁ Z₂ : Type} [Quandle Z₁] [Quandle Z₂] (ψ : Z₁ →◃ Z₂) (f : Q₁ →◃ Z₁),
      E Z₂ (ψ.comp f) = ψ.comp (E Z₁ f)) : Q₁ ≃◃ Q₂ where
  toFun := (E Q₂).symm (ShelfHom.id Q₂)
  invFun := E Q₁ (ShelfHom.id Q₁)
  map_act' := ((E Q₂).symm (ShelfHom.id Q₂)).map_act
  left_inv x := DFunLike.congr_fun ((E Q₁).injective (by
    rw [hnat, (E Q₂).apply_symm_apply, ShelfHom.comp_id] :
    E Q₁ ((E Q₁ (ShelfHom.id Q₁)).comp ((E Q₂).symm (ShelfHom.id Q₂))) =
      E Q₁ (ShelfHom.id Q₁))) x
  right_inv y := DFunLike.congr_fun (by
    rw [← hnat ((E Q₂).symm (ShelfHom.id Q₂)) (ShelfHom.id Q₁), ShelfHom.comp_id,
      (E Q₂).apply_symm_apply] :
    ((E Q₂).symm (ShelfHom.id Q₂)).comp (E Q₁ (ShelfHom.id Q₁)) = ShelfHom.id Q₂) y

private theorem equivOfHomEquiv_apply {Q₁ Q₂ : Type} [Quandle Q₁] [Quandle Q₂]
    (E : ∀ (Z : Type) [Quandle Z], (Q₁ →◃ Z) ≃ (Q₂ →◃ Z)) (hnat) (x : Q₁) :
    equivOfHomEquiv E hnat x = (E Q₂).symm (ShelfHom.id Q₂) x := by delta equivOfHomEquiv; rfl

private theorem equivOfHomEquiv_symm_apply {Q₁ Q₂ : Type} [Quandle Q₁] [Quandle Q₂]
    (E : ∀ (Z : Type) [Quandle Z], (Q₁ →◃ Z) ≃ (Q₂ →◃ Z)) (hnat) (y : Q₂) :
    (equivOfHomEquiv E hnat).symm y = E Q₁ (ShelfHom.id Q₁) y := by delta equivOfHomEquiv; rfl

namespace BraidClosure
section Carrier
variable {n : ℕ} (b : BraidGroup n)
/-- Canonical quandle structure on `PaperLib.Quandle.BraidClosure b`. -/
instance instQuandle : Quandle (BraidClosure b) :=
  _root_.Quandle.instQuandleQuotient (FreeQuandle.braidClosureSetoid b)

/-- `PaperLib.Quandle.BraidClosure b` is empty when `Fin n` is empty (`n = 0`). -/
instance instIsEmpty [IsEmpty (Fin n)] : IsEmpty (BraidClosure b) :=
  ⟨fun q ↦ Quotient.inductionOn q isEmptyElim⟩

private def ofFreeQuandle : FreeQuandle (Fin n) →◃ BraidClosure b :=
  Shelf.quotientMk (FreeQuandle.braidClosureSetoid b)

/-- The `k`-th meridian strand generator of `PaperLib.Quandle.BraidClosure b`. -/
def gen (k : Fin n) : BraidClosure b := ofFreeQuandle b (_root_.FreeQuandle.of k)

/-- `PaperLib.Quandle.BraidClosure b` is nonempty whenever `Fin n` is nonempty (`n ≥ 1`). -/
instance instNonempty [h : Nonempty (Fin n)] : Nonempty (BraidClosure b) := h.map (gen b)

/-- `PaperLib.Quandle.BraidClosure b` is inhabited whenever `Fin n` is inhabited (`n ≥ 1`). -/
instance instInhabited [Inhabited (Fin n)] : Inhabited (BraidClosure b) := ⟨gen b default⟩

@[simp, grind =] theorem braidAct_gen : Rack.braidAct b (gen b) = gen b := by
  ext k
  have hrel : ofFreeQuandle b (FreeQuandle.braidAut n b (_root_.FreeQuandle.of k)) = gen b k :=
    Quotient.sound (FreeQuandle.braidClosureSetoid_rel_braidAut_of b k)
  have hfun : ⇑(ofFreeQuandle b) ∘ _root_.FreeQuandle.of = gen b := rfl
  simpa only [FreeQuandle.map_braidAut_of, hfun] using hrel
end Carrier

/-- Shelf homomorphisms out of `BraidClosure b` are uniquely determined on `gen b`. -/
@[ext] theorem hom_ext {n : ℕ} {b : BraidGroup n} {R : Type*} [Rack R]
    {φ₁ φ₂ : BraidClosure b →◃ R} (h : ∀ k : Fin n, φ₁ (gen b k) = φ₂ (gen b k)) : φ₁ = φ₂ := by
  have hcomp : φ₁.comp (ofFreeQuandle b) = φ₂.comp (ofFreeQuandle b) := _root_.FreeQuandle.hom_ext h
  ext q; obtain ⟨x, rfl⟩ := Quotient.mk_surjective q; exact DFunLike.congr_fun hcomp x

section Universal
variable {n : ℕ} (b : BraidGroup n)
/-- Universal coloring adjunction `(BraidClosure b →◃ Q) ≃
{t : Fin n → Q // PaperLib.Rack.braidAct b t = t}`. -/
def homEquiv (Q : Type*) [Quandle Q] :
    (BraidClosure b →◃ Q) ≃ {t : Fin n → Q // Rack.braidAct b t = t} where
  toFun φ := ⟨φ ∘ gen b, by rw [← Rack.comp_braidAct, braidAct_gen]⟩
  invFun t :=
    Shelf.quotientLift (FreeQuandle.braidClosureSetoid b) (_root_.FreeQuandle.lift t.1) fun _ _ hr ↦
      _root_.Rack.map_eq_of_congrGen (_root_.FreeQuandle.lift t.1) (fun _ _ ⟨k, hu, hv⟩ ↦ by
        have ht : _root_.FreeQuandle.lift t.1 ∘ _root_.FreeQuandle.of = t.1 :=
          funext (_root_.FreeQuandle.lift_of t.1)
        rw [hu, hv, FreeQuandle.map_braidAut_of, _root_.FreeQuandle.lift_of, ht, t.2]) hr
  left_inv φ := hom_ext fun k ↦
    (DFunLike.congr_fun (Shelf.quotientLift_comp_quotientMk ..) _).trans
      (_root_.FreeQuandle.lift_of (φ ∘ gen b) k)
  right_inv t := Subtype.ext <| funext fun k ↦
    (DFunLike.congr_fun (Shelf.quotientLift_comp_quotientMk ..) _).trans
      (_root_.FreeQuandle.lift_of t.1 k)

@[simp, grind =] theorem homEquiv_apply (Q : Type*) [Quandle Q] (φ : BraidClosure b →◃ Q)
    (k : Fin n) : (homEquiv b Q φ).1 k = φ (gen b k) := (rfl)

@[simp, grind =] theorem homEquiv_symm_gen (Q : Type*) [Quandle Q]
    (t : {t : Fin n → Q // Rack.braidAct b t = t}) (k : Fin n) :
    (homEquiv b Q).symm t (gen b k) = t.1 k :=
  (DFunLike.congr_fun (Shelf.quotientLift_comp_quotientMk ..) _).trans
    (_root_.FreeQuandle.lift_of t.1 k)

/-- Naturality of `(BraidClosure.homEquiv b _).symm` under postcomposition with `ψ : Q₁ →◃ Q₂`. -/
theorem comp_homEquiv_symm {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (ψ : Q₁ →◃ Q₂)
    (t : {t : Fin n → Q₁ // Rack.braidAct b t = t}) :
    ψ.comp ((homEquiv b Q₁).symm t) =
      (homEquiv b Q₂).symm ⟨ψ ∘ t.1, by rw [← Rack.comp_braidAct, t.2]⟩ :=
  hom_ext fun _ ↦ by simp

/-- `BraidClosure b →◃ Q` is finite whenever `Q` is finite. -/
instance instFiniteHom (Q : Type*) [Quandle Q] [Finite Q] : Finite (BraidClosure b →◃ Q) :=
  Finite.of_equiv _ (homEquiv b Q).symm

/-- `BraidClosure b →◃ Q` has decidable equality whenever `Q` has decidable equality. -/
instance instDecidableEqHom (Q : Type*) [Quandle Q] [DecidableEq Q] :
    DecidableEq (BraidClosure b →◃ Q) := (homEquiv b Q).decidableEq

/-- `BraidClosure b →◃ Q` carries a `Fintype` structure for finite decidable `Q`. -/
instance instFintypeHom (Q : Type*) [Quandle Q] [Fintype Q] [DecidableEq Q] :
    Fintype (BraidClosure b →◃ Q) := Fintype.ofEquiv _ (homEquiv b Q).symm
end Universal

/-- Strand-count cast isomorphism `BraidClosure (h ▸ b) ≃◃ BraidClosure b` for `h : m = n`. -/
def castCongr {m n : ℕ} (h : m = n) (b : BraidGroup m) : BraidClosure (h ▸ b) ≃◃ BraidClosure b :=
  match h with | rfl => ShelfEquiv.refl (BraidClosure b)

@[simp, grind =] theorem castCongr_gen {m n : ℕ} (h : m = n) (b : BraidGroup m) (k : Fin n) :
    castCongr h b (gen (h ▸ b) k) = gen b (k.cast h.symm) := by subst h; rfl

@[simp, grind =] theorem castCongr_symm_gen {m n : ℕ} (h : m = n) (b : BraidGroup m) (j : Fin m) :
    (castCongr h b).symm (gen b j) = gen (h ▸ b) (j.cast h) := by subst h; rfl

/-- The closed-braid fundamental quandle of `1 : BraidGroup n` is isomorphic to `FreeQuandle`. -/
def oneEquivFreeQuandle (n : ℕ) : BraidClosure (1 : BraidGroup n) ≃◃ FreeQuandle (Fin n) :=
  equivOfHomEquiv
    (fun Z _ ↦ (homEquiv 1 Z).trans <| (Equiv.subtypeUnivEquiv fun t ↦ Rack.braidAct_one t).trans
      (_root_.FreeQuandle.liftEquiv (Fin n) Z).symm)
    (fun _ _ ↦ _root_.FreeQuandle.hom_ext fun _ ↦ by simp)

@[simp, grind =] theorem oneEquivFreeQuandle_gen (n : ℕ) (k : Fin n) :
    oneEquivFreeQuandle n (gen 1 k) = _root_.FreeQuandle.of k := by
  rw [oneEquivFreeQuandle, equivOfHomEquiv_apply]; simp

@[simp, grind =] theorem oneEquivFreeQuandle_symm_of (n : ℕ) (k : Fin n) :
    (oneEquivFreeQuandle n).symm (_root_.FreeQuandle.of k) = gen 1 k := by
  rw [oneEquivFreeQuandle, equivOfHomEquiv_symm_apply]; simp

section ConjugationAndStabilization
private def conjTupleEquiv {n : ℕ} (b c : BraidGroup n) (Z : Type) [Quandle Z] :
    {t : Fin n → Z // Rack.braidAct (c * b * c⁻¹) t = t} ≃
      {s : Fin n → Z // Rack.braidAct b s = s} where
  toFun t := ⟨Rack.braidAct c t.1, by
    conv_rhs => rw [← t.2]
    rw [Rack.braidAct_mul, Rack.braidAct_mul, Rack.braidAct_braidAct_inv]⟩
  invFun s := ⟨Rack.braidAct c⁻¹ s.1, by
    rw [Rack.braidAct_mul, Rack.braidAct_mul, Rack.braidAct_braidAct_inv, s.2]⟩
  left_inv t := Subtype.ext (Rack.braidAct_inv_braidAct c t.1)
  right_inv s := Subtype.ext (Rack.braidAct_braidAct_inv c s.1)

/-- Markov Move I (conjugation) invariance: `BraidClosure (c * b * c⁻¹) ≃◃ BraidClosure b`. -/
def conjEquiv {n : ℕ} (b c : BraidGroup n) : BraidClosure (c * b * c⁻¹) ≃◃ BraidClosure b :=
  equivOfHomEquiv
    (fun Z _ ↦ (homEquiv _ Z).trans ((conjTupleEquiv b c Z).trans (homEquiv b Z).symm))
    (fun ψ f ↦ hom_ext fun k ↦ by
      have hfun : (homEquiv (c * b * c⁻¹) _ (ψ.comp f)).1 =
          ψ ∘ (homEquiv (c * b * c⁻¹) _ f).1 := funext fun _ ↦ by simp
      simp only [Equiv.trans_apply, homEquiv_symm_gen, ShelfHom.comp_apply, conjTupleEquiv,
        Equiv.coe_fn_mk, hfun, ← Rack.map_braidAct_apply])

@[simp, grind =] theorem conjEquiv_gen {n : ℕ} (b c : BraidGroup n) (k : Fin n) :
    conjEquiv b c (gen (c * b * c⁻¹) k) = Rack.braidAct c⁻¹ (gen b) k := by
  rw [conjEquiv, equivOfHomEquiv_apply]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, homEquiv_symm_gen, conjTupleEquiv,
    Equiv.coe_fn_symm_mk]; rfl

@[simp, grind =] theorem conjEquiv_symm_gen {n : ℕ} (b c : BraidGroup n) (k : Fin n) :
    (conjEquiv b c).symm (gen b k) = Rack.braidAct c (gen (c * b * c⁻¹)) k := by
  rw [conjEquiv, equivOfHomEquiv_symm_apply]
  simp only [Equiv.trans_apply, homEquiv_symm_gen, conjTupleEquiv, Equiv.coe_fn_mk]; rfl

variable {n : ℕ} (b : BraidGroup (n + 1))

private theorem strand_last : strand (n := n + 2) (Fin.last n) = (Fin.last n).castSucc :=
  Fin.ext (by simp [TauCeti.BraidGroup.val_strand])

private theorem strandSucc_last : strandSucc (n := n + 2) (Fin.last n) = Fin.last (n + 1) :=
  Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc])

private theorem braidGenFun_last_snoc_self {Z : Type*} [Quandle Z] (s : Fin (n + 1) → Z) :
    Rack.braidGenFun (n := n + 2) (Fin.last n) (Fin.snoc s (s (Fin.last n))) =
      Fin.snoc s (s (Fin.last n)) := by
  ext k; simp only [Rack.braidGenFun_def, strand_last, strandSucc_last]
  split_ifs <;> simp_all [_root_.Quandle.fix]

private theorem braidGenFun_last_snoc_eq {Z : Type*} [Quandle Z]
    (u v : Fin (n + 1) → Z) (x : Z) :
    Rack.braidGenFun (n := n + 2) (Fin.last n) (Fin.snoc u x) = Fin.snoc v x ↔
      u = v ∧ x = v (Fin.last n) := by
  refine ⟨fun h ↦ ?_, fun ⟨huv, hx⟩ ↦ by rw [huv, hx, braidGenFun_last_snoc_self]⟩
  have hux : u (Fin.last n) = x := by
    have hl := congrFun h (Fin.last (n + 1))
    rwa [← strandSucc_last, Rack.braidGenFun_strandSucc, strand_last, Fin.snoc_castSucc,
      strandSucc_last, Fin.snoc_last] at hl
  have hsnoc : Fin.snoc (α := fun _ : Fin (n + 2) ↦ Z) u x = Fin.snoc v x := by
    rwa [← hux, braidGenFun_last_snoc_self, hux] at h
  have huv : u = v := funext fun j ↦ by
    simpa only [Fin.snoc_castSucc] using congrFun hsnoc j.castSucc
  exact ⟨huv, huv ▸ hux.symm⟩

private theorem stabilize_fixed_iff {Z : Type*} [Quandle Z] (s : Fin (n + 1) → Z) (x : Z) :
    Rack.braidAct (strandIncl b * sigma (Fin.last n)) (Fin.snoc s x) = Fin.snoc s x ↔
      Rack.braidAct b s = s ∧ x = s (Fin.last n) := by
  rw [Rack.braidAct_mul, Rack.braidAct_strandIncl_snoc, Rack.braidAct_sigma,
    braidGenFun_last_snoc_eq]

private theorem stabilizeInv_fixed_iff {Z : Type*} [Quandle Z] (s : Fin (n + 1) → Z) (x : Z) :
    Rack.braidAct (strandIncl b * (sigma (Fin.last n))⁻¹) (Fin.snoc s x) = Fin.snoc s x ↔
      Rack.braidAct b s = s ∧ x = s (Fin.last n) := by
  rw [Rack.braidAct_mul, Rack.braidAct_strandIncl_snoc, Rack.braidAct_inv_sigma]
  refine ⟨fun h ↦ ?_, fun ⟨hbs, hx⟩ ↦ ?_⟩
  · have hrev : Fin.snoc (α := fun _ : Fin (n + 2) ↦ Z) (Rack.braidAct b s) x =
        Rack.braidGenFun (n := n + 2) (Fin.last n) (Fin.snoc s x) := by
      rw [← h, Rack.braidGenFun_braidGenInvFun]
    obtain ⟨hsu, hx'⟩ := (braidGenFun_last_snoc_eq s (Rack.braidAct b s) x).mp hrev.symm
    exact ⟨hsu.symm, hsu ▸ hx'⟩
  · rw [hbs, hx, ← braidGenFun_last_snoc_self s, Rack.braidGenInvFun_braidGenFun,
      braidGenFun_last_snoc_self]

private def stabilizeAuxEquiv (b' : BraidGroup (n + 2))
    (hfix : ∀ {Z : Type} [Quandle Z] (s : Fin (n + 1) → Z) (x : Z),
      Rack.braidAct b' (Fin.snoc s x) = Fin.snoc s x ↔
        Rack.braidAct b s = s ∧ x = s (Fin.last n)) : BraidClosure b' ≃◃ BraidClosure b :=
  equivOfHomEquiv
    (fun Z _ ↦ (homEquiv b' Z).trans <|
      ({ toFun := fun t ↦ ⟨Fin.init t.1, ((hfix _ _).mp (Fin.snoc_init_self t.1 ▸ t.2)).1⟩
         invFun := fun s ↦ ⟨Fin.snoc s.1 (s.1 (Fin.last n)), (hfix s.1 _).mpr ⟨s.2, rfl⟩⟩
         left_inv := fun t ↦ Subtype.ext <| by
           have ht := (hfix _ _).mp (Fin.snoc_init_self t.1 ▸ t.2)
           conv_rhs => rw [← Fin.snoc_init_self t.1, ht.2]
         right_inv := fun s ↦ Subtype.ext <| funext fun j ↦ by
           dsimp only [Fin.init]; exact Fin.snoc_castSucc _ _ j } :
        {t : Fin (n + 2) → Z // Rack.braidAct b' t = t} ≃
          {s : Fin (n + 1) → Z // Rack.braidAct b s = s}).trans (homEquiv b Z).symm)
    (fun _ _ ↦ hom_ext fun _ ↦ by simp [Fin.init])

/-- Markov Move II (positive stabilization) invariance:
`BraidClosure (strandIncl b * sigma (Fin.last n)) ≃◃ BraidClosure b`. -/
def stabilizeEquiv : BraidClosure (strandIncl b * sigma (Fin.last n)) ≃◃ BraidClosure b :=
  stabilizeAuxEquiv b _ (stabilize_fixed_iff b)

@[simp, grind =] theorem stabilizeEquiv_gen_castSucc (j : Fin (n + 1)) :
    stabilizeEquiv b (gen (strandIncl b * sigma (Fin.last n)) j.castSucc) = gen b j := by
  rw [stabilizeEquiv, stabilizeAuxEquiv, equivOfHomEquiv_apply]; simp

@[simp, grind =] theorem stabilizeEquiv_gen_last :
    stabilizeEquiv b (gen (strandIncl b * sigma (Fin.last n)) (Fin.last (n + 1))) =
      gen b (Fin.last n) := by
  rw [stabilizeEquiv, stabilizeAuxEquiv, equivOfHomEquiv_apply]; simp

@[simp, grind =] theorem stabilizeEquiv_symm_gen (j : Fin (n + 1)) :
    (stabilizeEquiv b).symm (gen b j) = gen (strandIncl b * sigma (Fin.last n)) j.castSucc := by
  rw [stabilizeEquiv, stabilizeAuxEquiv, equivOfHomEquiv_symm_apply]; simp [Fin.init]

/-- Markov Move II (negative stabilization) invariance:
`BraidClosure (strandIncl b * (sigma (Fin.last n))⁻¹) ≃◃ BraidClosure b`. -/
def stabilizeInvEquiv : BraidClosure (strandIncl b * (sigma (Fin.last n))⁻¹) ≃◃ BraidClosure b :=
  stabilizeAuxEquiv b _ (stabilizeInv_fixed_iff b)

@[simp, grind =] theorem stabilizeInvEquiv_gen_castSucc (j : Fin (n + 1)) :
    stabilizeInvEquiv b (gen (strandIncl b * (sigma (Fin.last n))⁻¹) j.castSucc) = gen b j := by
  rw [stabilizeInvEquiv, stabilizeAuxEquiv, equivOfHomEquiv_apply]; simp

@[simp, grind =] theorem stabilizeInvEquiv_gen_last :
    stabilizeInvEquiv b (gen (strandIncl b * (sigma (Fin.last n))⁻¹) (Fin.last (n + 1))) =
      gen b (Fin.last n) := by
  rw [stabilizeInvEquiv, stabilizeAuxEquiv, equivOfHomEquiv_apply]; simp

@[simp, grind =] theorem stabilizeInvEquiv_symm_gen (j : Fin (n + 1)) :
    (stabilizeInvEquiv b).symm (gen b j) =
      gen (strandIncl b * (sigma (Fin.last n))⁻¹) j.castSucc := by
  rw [stabilizeInvEquiv, stabilizeAuxEquiv, equivOfHomEquiv_symm_apply]; simp [Fin.init]
end ConjugationAndStabilization
end BraidClosure

/-- Fundamental quandle of a closed braid `β : TauCeti.MarkovBraid`. -/
@[expose] def MarkovFundamental (β : MarkovBraid) : Type := BraidClosure β.braid

namespace MarkovFundamental
section Basic
variable (β : MarkovBraid)
/-- Canonical quandle structure on `PaperLib.Quandle.MarkovFundamental β`. -/
instance instQuandle : Quandle (MarkovFundamental β) := BraidClosure.instQuandle β.braid

/-- `PaperLib.Quandle.MarkovFundamental β` is always nonempty. -/
instance instNonempty : Nonempty (MarkovFundamental β) := BraidClosure.instNonempty β.braid

/-- `PaperLib.Quandle.MarkovFundamental β` is always inhabited. -/
instance instInhabited : Inhabited (MarkovFundamental β) := BraidClosure.instInhabited β.braid

/-- The `k`-th meridian strand generator of `PaperLib.Quandle.MarkovFundamental β`. -/
def gen (k : Fin (β.predStrands + 1)) : MarkovFundamental β := BraidClosure.gen β.braid k

@[simp, grind =] theorem braidAct_gen : Rack.braidAct β.braid (gen β) = gen β :=
  BraidClosure.braidAct_gen β.braid

/-- Universal coloring equivalence `(MarkovFundamental β →◃ Q) ≃
{t : Fin (β.predStrands + 1) → Q // PaperLib.Rack.braidAct β.braid t = t}`. -/
def homEquiv (Q : Type*) [Quandle Q] :
    (MarkovFundamental β →◃ Q) ≃
      {t : Fin (β.predStrands + 1) → Q // Rack.braidAct β.braid t = t} :=
  BraidClosure.homEquiv β.braid Q

@[simp, grind =] theorem homEquiv_apply (Q : Type*) [Quandle Q]
    (φ : MarkovFundamental β →◃ Q) (k : Fin (β.predStrands + 1)) :
    (homEquiv β Q φ).1 k = φ (gen β k) := (rfl)

@[simp, grind =] theorem homEquiv_symm_gen (Q : Type*) [Quandle Q]
    (t : {t : Fin (β.predStrands + 1) → Q // Rack.braidAct β.braid t = t})
    (k : Fin (β.predStrands + 1)) : (homEquiv β Q).symm t (gen β k) = t.1 k :=
  BraidClosure.homEquiv_symm_gen β.braid Q t k

/-- `MarkovFundamental β →◃ Q` is finite whenever `Q` is finite. -/
instance instFiniteHom (Q : Type*) [Quandle Q] [Finite Q] : Finite (MarkovFundamental β →◃ Q) :=
  BraidClosure.instFiniteHom β.braid Q

/-- `MarkovFundamental β →◃ Q` has decidable equality whenever `Q` has decidable equality. -/
instance instDecidableEqHom (Q : Type*) [Quandle Q] [DecidableEq Q] :
    DecidableEq (MarkovFundamental β →◃ Q) := BraidClosure.instDecidableEqHom β.braid Q

/-- `MarkovFundamental β →◃ Q` carries a `Fintype` structure for finite decidable `Q`. -/
instance instFintypeHom (Q : Type*) [Quandle Q] [Fintype Q] [DecidableEq Q] :
    Fintype (MarkovFundamental β →◃ Q) := BraidClosure.instFintypeHom β.braid Q
end Basic

/-- Shelf homomorphisms out of `PaperLib.Quandle.MarkovFundamental β` are determined on `gen β`. -/
@[ext] theorem hom_ext {β : MarkovBraid} {R : Type*} [Rack R] {φ₁ φ₂ : MarkovFundamental β →◃ R}
    (h : ∀ k : Fin (β.predStrands + 1), φ₁ (gen β k) = φ₂ (gen β k)) : φ₁ = φ₂ :=
  BraidClosure.hom_ext h

/-- Every elementary Markov move induces a quandle isomorphism of
`PaperLib.Quandle.MarkovFundamental`. -/
theorem nonempty_equiv_of_isMarkovMove {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    Nonempty (MarkovFundamental β ≃◃ MarkovFundamental γ) := by
  cases h with
  | conj b c => exact ⟨BraidClosure.conjEquiv b c⟩
  | stabilize b => exact ⟨BraidClosure.stabilizeEquiv b⟩
  | stabilizeInv b => exact ⟨BraidClosure.stabilizeInvEquiv b⟩

/-- Joyce--Birman--Fenn--Rourke Markov invariance: Markov-equivalent braids have isomorphic
closed-braid fundamental quandles. -/
theorem nonempty_equiv_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    Nonempty (MarkovFundamental β ≃◃ MarkovFundamental γ) :=
  h.induction (fun hmove ↦ nonempty_equiv_of_isMarkovMove hmove)
    (fun β ↦ ⟨ShelfEquiv.refl (MarkovFundamental β)⟩) (fun _ ⟨e⟩ ↦ ⟨e.symm⟩)
    (fun _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩)

/-- Markov-equivalent braids have isomorphic Cho--Nelson quandle coloring quivers. -/
theorem nonempty_coloringQuiver_equiv_of_markovEquiv {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) (X : Type*) [Quandle X] (S : Set (X →◃ X)) :
    Nonempty (Quiver.Equiv (ColoringQuiver (MarkovFundamental β) X S)
      (ColoringQuiver (MarkovFundamental γ) X S)) :=
  let ⟨e⟩ := nonempty_equiv_of_markovEquiv h; ⟨ColoringQuiver.congrLeft e S⟩

/-- Markov-equivalent braids have equal quandle coloring counts into any finite target quandle. -/
theorem card_hom_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ)
    (X : Type*) [Quandle X] [Fintype X] [DecidableEq X] :
    Fintype.card (MarkovFundamental β →◃ X) = Fintype.card (MarkovFundamental γ →◃ X) :=
  let ⟨e⟩ := nonempty_equiv_of_markovEquiv h
  Fintype.card_congr <| (ColoringQuiver.equivHom _ X Set.univ).symm.trans <|
    (ColoringQuiver.congrLeft e Set.univ).objEquiv.trans (ColoringQuiver.equivHom _ X Set.univ)
end MarkovFundamental

private theorem braidGenFun_zero_dihedral {m : ℕ} (a b : ZMod m) :
    Rack.braidGenFun (n := 2) (0 : Fin 1)
      (fun k : Fin 2 ↦ Dihedral.ofZMod (if k = 0 then a else b)) =
      fun k : Fin 2 ↦ Dihedral.ofZMod (if k = 0 then 2 * a - b else a) := by
  have hs : strand (n := 2) (0 : Fin 1) = 0 := Fin.ext (by simp)
  have hss : strandSucc (n := 2) (0 : Fin 1) = 1 := Fin.ext (by simp)
  ext k; fin_cases k <;> simp [Rack.braidGenFun_def, hs, hss]

private theorem braidAct_trefoil_dihedral_three (t : Fin 2 → Dihedral 3) :
    Rack.braidAct (sigma (0 : Fin 1) ^ 3) t = t := by
  let a := Dihedral.toZMod (t 0); let b := Dihedral.toZMod (t 1)
  have ht : t = fun k : Fin 2 ↦ Dihedral.ofZMod (if k = 0 then a else b) := by
    ext k; fin_cases k <;> simp [a, b]
  have hchar (z : ZMod 3) : (3 : ZMod 3) * z = 0 := by
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
  rw [Rack.braidAct_pow, Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_one, Rack.braidAct_sigma, Rack.braidAct_sigma, Rack.braidAct_sigma, ht,
    braidGenFun_zero_dihedral, braidGenFun_zero_dihedral, braidGenFun_zero_dihedral]
  rw [(show 2 * (2 * (2 * a - b) - a) - (2 * a - b) = a + (3 : ZMod 3) * (a - b) by ring).trans
      (by rw [hchar, add_zero]),
    (show 2 * (2 * a - b) - a = b + (3 : ZMod 3) * (a - b) by ring).trans
      (by rw [hchar, add_zero])]

/-- The closed trefoil braid `⟨1, sigma 0 ^ 3⟩` admits `9` Fox 3-colorings into `Dihedral 3`. -/
theorem card_hom_trefoil_dihedral_three :
    Fintype.card (MarkovFundamental ⟨1, sigma 0 ^ 3⟩ →◃ Dihedral 3) = 9 := by
  rw [Fintype.card_congr (MarkovFundamental.homEquiv _ (Dihedral 3)),
    Fintype.card_congr (Equiv.subtypeUnivEquiv braidAct_trefoil_dihedral_three),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_congr (Dihedral.equivZMod 3), ZMod.card]
  decide

/-- The 1-strand unknot braid `⟨0, 1⟩` admits `3` Fox 3-colorings into `Dihedral 3`. -/
theorem card_hom_unknot_dihedral_three :
    Fintype.card (MarkovFundamental ⟨0, 1⟩ →◃ Dihedral 3) = 3 := by
  rw [Fintype.card_congr (MarkovFundamental.homEquiv _ (Dihedral 3)),
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun t ↦ Rack.braidAct_one t),
    Fintype.card_fun, Fintype.card_fin, pow_one, Fintype.card_congr (Dihedral.equivZMod 3),
    ZMod.card]

/-- Separation of single-component braid closures via `PaperLib.Quandle.MarkovFundamental`: the
trefoil braid `⟨1, sigma 0 ^ 3⟩` is not Markov equivalent to the unknot braid `⟨0, 1⟩`. -/
theorem not_markovEquiv_trefoil_unknot : ¬ MarkovEquiv ⟨1, sigma 0 ^ 3⟩ ⟨0, 1⟩ := by
  intro h
  have hcard := MarkovFundamental.card_hom_eq_of_markovEquiv h (Dihedral 3)
  rw [card_hom_trefoil_dihedral_three, card_hom_unknot_dihedral_three] at hcard
  omega
end Quandle

end PaperLib
end
