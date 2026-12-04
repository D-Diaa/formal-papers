module

public import PaperLib.Topology.Category.InverseLimit
public import PaperLib.Topology.Category.LadderHom
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Induced Sequential Limit Maps of Ladder Morphisms and Real Tower Limits

This module formalizes the induced maps $\Phi_L \colon \varprojlim C \to \varprojlim D$ on
sequential inverse limits associated to ladder morphisms $L = (m, n, d) \colon C \to D$, their
target-index evaluations and functoriality with respect to identity and composition, their
continuity and bundled `ContinuousMap` lifts for continuous bonding and level maps, and concrete
sequential inverse limit witnesses on the halving and quartering real towers
$(\mathbb{R}, x \mapsto x / 2)$ and $(\mathbb{R}, y \mapsto y / 4)$ as well as the dyadic and
quadric integer towers and constant towers.

## Main declarations

* `Topology.LadderHom.toLimitMap`: the induced map $\Phi_L \colon \varprojlim C \to \varprojlim D$
  of a ladder morphism `L : LadderHom C D`, sending $x \in \varprojlim C$ coordinatewise to
  $j \mapsto g_{j, n(j)}(d_j(x_{m(j)}))$, together with `Topology.LadderHom.toLimitMap_apply`,
  `Topology.LadderHom.proj_comp_toLimitMap`, and `Topology.LadderHom.toLimitMap_apply_n`.
* `Topology.LadderHom.id_toLimitMap` and `Topology.LadderHom.comp_toLimitMap`: identity and
  composition functoriality of `Topology.LadderHom.toLimitMap`, together with pointwise forms
  `Topology.LadderHom.id_toLimitMap_apply` and `Topology.LadderHom.comp_toLimitMap_apply`.
* `Topology.LadderHom.continuous_toLimitMap` and `Topology.LadderHom.toContinuousLimitMap`:
  continuity and bundled `C(InverseLimit C, InverseLimit D)` induced limit map when all bonding
  maps of `D` and level maps of `L` are continuous, together with
  `Topology.LadderHom.id_toContinuousLimitMap` and `Topology.LadderHom.comp_toContinuousLimitMap`.
* `Topology.halvingRealSeq` and `Topology.quarteringRealSeq`: the halving and quartering real
  towers $(\mathbb{R}, x \mapsto x / 2)_{n \in \mathbb{N}}$ and
  $(\mathbb{R}, y \mapsto y / 4)_{n \in \mathbb{N}}$, shown distinct in
  `Topology.halvingRealSeq_ne_quarteringRealSeq` with continuous bonding maps and nontrivial
  sequential inverse limits `Topology.nontrivial_inverseLimit_halvingRealSeq` and
  `Topology.nontrivial_inverseLimit_quarteringRealSeq`.
* `Topology.subsingleton_inverseLimit_dyadicIntSeq`,
  `Topology.subsingleton_inverseLimit_quadricIntSeq`,
  `Topology.nontrivial_inverseLimit_const_bool`, and
  `Topology.nontrivial_inverseLimit_const_int`: single-point sequential inverse limits of the
  dyadic and quadric integer towers on $\mathbb{Z}$ contrasted with nontrivial sequential inverse
  limits of the constant towers on $\mathrm{Bool}$ and $\mathbb{Z}$.
-/

@[expose] public section

namespace Topology

namespace LadderHom

universe u v w

section LimitMap

variable {C : InverseSeq.{u}} {D : InverseSeq.{v}} {E : InverseSeq.{w}}

/-- Single-step coherence of $(g_{j, n(j)}(d_j(x_{m(j)})))_{j \in \mathbb{N}}$ in `D` for any
thread $x \in \varprojlim C$. -/
lemma bond_toLimitMap_coord (L : LadderHom C D) (x : InverseLimit C) (j : ℕ) :
    D.bond j (D.bondingMap (j + 1) (L.n (j + 1)) (L.id_le_n (j + 1))
        (L.d (j + 1) (x (L.m (j + 1))))) =
      D.bondingMap j (L.n j) (L.id_le_n j) (L.d j (x (L.m j))) := by
  have hj : j ≤ L.n j := L.id_le_n j
  have hnj : j + 1 ≤ L.n (j + 1) := L.id_le_n (j + 1)
  have hnj_le : L.n j ≤ L.n (j + 1) := L.le_n (Nat.le_succ j)
  have hmj_le : L.m j ≤ L.m (j + 1) := L.le_m (Nat.le_succ j)
  rw [D.bondingMap_succ_left hnj, ← D.bondingMap_comp hj hnj_le,
    ← L.d_comp_bondingMap (Nat.le_succ j) (x (L.m (j + 1))),
    InverseLimit.bondingMap_proj x hmj_le]

/-- The induced limit map $\Phi_L \colon \varprojlim C \to \varprojlim D$ of a ladder morphism
$L = (m, n, d) \colon C \to D$, with $j$-th coordinate $g_{j, n(j)}(d_j(x_{m(j)}))$. -/
def toLimitMap (L : LadderHom C D) (x : InverseLimit C) : InverseLimit D :=
  ⟨fun j ↦ D.bondingMap j (L.n j) (L.id_le_n j) (L.d j (x (L.m j))),
    L.bond_toLimitMap_coord x⟩

/-- Definitional unfolding of `Topology.LadderHom.toLimitMap`. -/
lemma toLimitMap_def (L : LadderHom C D) :
    L.toLimitMap =
      fun x ↦ ⟨fun j ↦ D.bondingMap j (L.n j) (L.id_le_n j) (L.d j (x (L.m j))),
        L.bond_toLimitMap_coord x⟩ := rfl

@[simp, grind =]
lemma toLimitMap_apply (L : LadderHom C D) (x : InverseLimit C) (j : ℕ) :
    L.toLimitMap x j = D.bondingMap j (L.n j) (L.id_le_n j) (L.d j (x (L.m j))) := rfl

/-- Postcomposing `Topology.LadderHom.toLimitMap` with the $j$-th coordinate projection of `D`
equals $g_{j, n(j)} \circ d_j \circ p^C_{m(j)}$. -/
lemma proj_comp_toLimitMap (L : LadderHom C D) (j : ℕ) :
    InverseLimit.proj D j ∘ L.toLimitMap =
      fun x ↦ D.bondingMap j (L.n j) (L.id_le_n j) (L.d j (InverseLimit.proj C (L.m j) x)) := rfl

/-- At target index $n(k)$, the induced limit map of a ladder morphism satisfies
$\Phi_L(x)_{n(k)} = d_k(x_{m(k)})$. -/
lemma toLimitMap_apply_n (L : LadderHom C D) (x : InverseLimit C) (k : ℕ) :
    L.toLimitMap x (L.n k) = L.d k (x (L.m k)) := by
  have hk : k ≤ L.n k := L.id_le_n k
  rw [toLimitMap_apply, ← L.d_comp_bondingMap hk (x (L.m (L.n k))),
    InverseLimit.bondingMap_proj x (L.le_m hk)]

/-- The identity ladder morphism on `C` induces the identity map on `Topology.InverseLimit C`. -/
@[simp, grind =]
lemma id_toLimitMap (C : InverseSeq.{u}) : (LadderHom.id C).toLimitMap = _root_.id := by
  funext x
  exact InverseLimit.ext fun j ↦ by simp

/-- Pointwise evaluation `(LadderHom.id C).toLimitMap x = x` on `Topology.InverseLimit C`. -/
lemma id_toLimitMap_apply (C : InverseSeq.{u}) (x : InverseLimit C) :
    (LadderHom.id C).toLimitMap x = x := by
  simp

/-- Functoriality `(L₁.comp L₂).toLimitMap = L₂.toLimitMap ∘ L₁.toLimitMap` of induced sequential
limit maps under diagrammatic ladder composition. -/
@[simp, grind =]
lemma comp_toLimitMap (L₁ : LadderHom C D) (L₂ : LadderHom D E) :
    (L₁.comp L₂).toLimitMap = L₂.toLimitMap ∘ L₁.toLimitMap := by
  funext x
  exact InverseLimit.ext fun j ↦ by
    simp only [toLimitMap_apply, comp_n, comp_d, comp_m, Function.comp_apply]

/-- Pointwise functoriality `(L₁.comp L₂).toLimitMap x = L₂.toLimitMap (L₁.toLimitMap x)` of
induced sequential limit maps. -/
lemma comp_toLimitMap_apply (L₁ : LadderHom C D) (L₂ : LadderHom D E) (x : InverseLimit C) :
    (L₁.comp L₂).toLimitMap x = L₂.toLimitMap (L₁.toLimitMap x) := by
  simp

end LimitMap

section ContinuousLimitMap

variable {C : InverseSeq.{u}} {D : InverseSeq.{v}} {E : InverseSeq.{w}}
  [∀ n, TopologicalSpace (C.obj n)]
  [∀ n, TopologicalSpace (D.obj n)]
  [∀ n, TopologicalSpace (E.obj n)]

/-- Continuity of `Topology.LadderHom.toLimitMap` when all single-step bonding maps of `D` and all
level maps $d_k$ of `L` are continuous. -/
lemma continuous_toLimitMap (L : LadderHom C D) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) : Continuous L.toLimitMap := by
  have heq : L.toLimitMap =
      InverseLimit.lift D (fun j y ↦ D.bondingMap j (L.n j) (L.id_le_n j) (L.d j (y (L.m j))))
        (fun j y ↦ L.bond_toLimitMap_coord y j) :=
    InverseLimit.lift_unique _ _ fun _ _ ↦ rfl
  rw [heq]
  refine InverseLimit.continuous_lift _ _ fun j ↦ ?_
  exact (D.continuous_bondingMap hD (L.id_le_n j)).comp
    ((hd j).comp (InverseLimit.continuous_proj (L.m j)))

/-- The bundled continuous limit map `C(InverseLimit C, InverseLimit D)` induced by a ladder
morphism `L : LadderHom C D` when all bonding maps of `D` and level maps of `L` are continuous. -/
def toContinuousLimitMap (L : LadderHom C D) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) : C(InverseLimit C, InverseLimit D) :=
  ⟨L.toLimitMap, L.continuous_toLimitMap hD hd⟩

/-- Definitional unfolding of `Topology.LadderHom.toContinuousLimitMap`. -/
lemma toContinuousLimitMap_def (L : LadderHom C D) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) :
    L.toContinuousLimitMap hD hd = ⟨L.toLimitMap, L.continuous_toLimitMap hD hd⟩ := rfl

@[simp, grind =]
lemma toContinuousLimitMap_apply (L : LadderHom C D) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) (x : InverseLimit C) :
    L.toContinuousLimitMap hD hd x = L.toLimitMap x := rfl

/-- The identity ladder morphism on a continuous inverse sequence `C` induces the identity bundled
`ContinuousMap` on `Topology.InverseLimit C`. -/
@[simp, grind =]
lemma id_toContinuousLimitMap (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n))
    (hid : ∀ k, Continuous ((LadderHom.id C).d k) := fun _ ↦ continuous_id) :
    (LadderHom.id C).toContinuousLimitMap hC hid = ContinuousMap.id (InverseLimit C) := by
  ext x
  simp

/-- Functoriality of `Topology.LadderHom.toContinuousLimitMap` under composition of continuous
ladder morphisms. -/
@[simp, grind =]
lemma comp_toContinuousLimitMap (L₁ : LadderHom C D) (L₂ : LadderHom D E)
    (hD : ∀ n, Continuous (D.bond n)) (hE : ∀ n, Continuous (E.bond n))
    (hd₁ : ∀ k, Continuous (L₁.d k)) (hd₂ : ∀ k, Continuous (L₂.d k))
    (hd₁₂ : ∀ k, Continuous ((L₁.comp L₂).d k) := continuous_comp_d hD hd₁ hd₂) :
    (L₁.comp L₂).toContinuousLimitMap hE hd₁₂ =
      (L₂.toContinuousLimitMap hE hd₂).comp (L₁.toContinuousLimitMap hD hd₁) := by
  ext x
  simp

end ContinuousLimitMap

end LadderHom

section RealAndIntTowers

/-- The halving real tower $(\mathbb{R}, x \mapsto x / 2)_{n \in \mathbb{N}}$. -/
noncomputable abbrev halvingRealSeq : InverseSeq.{0} where
  obj _ := ℝ
  bond _ x := x / 2

/-- The quartering real tower $(\mathbb{R}, y \mapsto y / 4)_{n \in \mathbb{N}}$. -/
noncomputable abbrev quarteringRealSeq : InverseSeq.{0} where
  obj _ := ℝ
  bond _ y := y / 4

/-- The halving and quartering real towers are distinct inverse sequences on $\mathbb{R}$. -/
theorem halvingRealSeq_ne_quarteringRealSeq : halvingRealSeq ≠ quarteringRealSeq := by
  intro h
  have h0 : HEq halvingRealSeq.bond quarteringRealSeq.bond := h ▸ HEq.rfl
  have h1 : (1 : ℝ) / 2 = (1 : ℝ) / 4 := congrFun (congrFun (eq_of_heq h0) 0) 1
  norm_num at h1

/-- Every single-step bonding map $x \mapsto x / 2$ of `Topology.halvingRealSeq` is continuous. -/
lemma continuous_halvingRealSeq_bond (n : ℕ) : Continuous (halvingRealSeq.bond n) := by
  change Continuous fun x : ℝ ↦ x / 2
  fun_prop

/-- Every single-step bonding map $y \mapsto y / 4$ of `Topology.quarteringRealSeq` is
continuous. -/
lemma continuous_quarteringRealSeq_bond (n : ℕ) : Continuous (quarteringRealSeq.bond n) := by
  change Continuous fun y : ℝ ↦ y / 4
  fun_prop

/-- The sequential inverse limit of `Topology.halvingRealSeq` is nontrivial, witnessed by the
threads $(0)_{n \in \mathbb{N}}$ and $(2^n)_{n \in \mathbb{N}}$. -/
theorem nontrivial_inverseLimit_halvingRealSeq :
    Nontrivial (InverseLimit halvingRealSeq) := by
  let z0 : InverseLimit halvingRealSeq :=
    ⟨fun _ ↦ (0 : ℝ), fun _ ↦ by change (0 : ℝ) / 2 = 0; norm_num⟩
  let z1 : InverseLimit halvingRealSeq :=
    ⟨fun n ↦ (2 : ℝ) ^ n, fun n ↦ by change (2 : ℝ) ^ (n + 1) / 2 = (2 : ℝ) ^ n; ring⟩
  refine ⟨z0, z1, fun h ↦ ?_⟩
  have h0 : z0 0 = z1 0 := congrArg (InverseLimit.proj halvingRealSeq 0) h
  change (0 : ℝ) = (2 : ℝ) ^ 0 at h0
  norm_num at h0

/-- The sequential inverse limit of `Topology.quarteringRealSeq` is nontrivial, witnessed by the
threads $(0)_{n \in \mathbb{N}}$ and $(4^n)_{n \in \mathbb{N}}$. -/
theorem nontrivial_inverseLimit_quarteringRealSeq :
    Nontrivial (InverseLimit quarteringRealSeq) := by
  let z0 : InverseLimit quarteringRealSeq :=
    ⟨fun _ ↦ (0 : ℝ), fun _ ↦ by change (0 : ℝ) / 4 = 0; norm_num⟩
  let z1 : InverseLimit quarteringRealSeq :=
    ⟨fun n ↦ (4 : ℝ) ^ n, fun n ↦ by change (4 : ℝ) ^ (n + 1) / 4 = (4 : ℝ) ^ n; ring⟩
  refine ⟨z0, z1, fun h ↦ ?_⟩
  have h0 : z0 0 = z1 0 := congrArg (InverseLimit.proj quarteringRealSeq 0) h
  change (0 : ℝ) = (4 : ℝ) ^ 0 at h0
  norm_num at h0

private lemma int_seq_eq_zero {p : ℕ} (hp : 2 ≤ p) (z : ℕ → ℤ)
    (hstep : ∀ n : ℕ, (p : ℤ) * z (n + 1) = z n) (n : ℕ) : z n = 0 := by
  have hiter : ∀ k : ℕ, p ^ k * (z (n + k)).natAbs = (z n).natAbs := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : p * (z (n + k + 1)).natAbs = (z (n + k)).natAbs := by
        have h1 := congrArg Int.natAbs (hstep (n + k))
        simpa [Int.natAbs_mul] using h1
      have heq : (z (n + (k + 1))).natAbs = (z (n + k + 1)).natAbs := rfl
      rw [heq, pow_succ, mul_assoc, hs, ih]
  by_contra ha
  have hmul : p ^ (z n).natAbs * (z (n + (z n).natAbs)).natAbs = (z n).natAbs :=
    hiter (z n).natAbs
  have hm : 1 ≤ (z (n + (z n).natAbs)).natAbs := by
    refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
    rw [hm0, mul_zero] at hmul
    exact ha (Int.natAbs_eq_zero.mp hmul.symm)
  have hle : p ^ (z n).natAbs ≤ p ^ (z n).natAbs * (z (n + (z n).natAbs)).natAbs :=
    Nat.le_mul_of_pos_right (p ^ (z n).natAbs) hm
  have h1 : p ^ (z n).natAbs ≤ (z n).natAbs := hle.trans_eq hmul
  have h2 : (z n).natAbs < p ^ (z n).natAbs :=
    Nat.lt_pow_self (Nat.lt_of_lt_of_le Nat.one_lt_two hp)
  omega

/-- Although `Topology.dyadicIntSeq` has nontrivial level sets $\mathbb{Z}$, its sequential inverse
limit consists solely of the zero thread, illustrating how passing to $\varprojlim C$ forgets
stagewise tower data when bonding maps are non-surjective. -/
theorem subsingleton_inverseLimit_dyadicIntSeq :
    Subsingleton (InverseLimit dyadicIntSeq) :=
  ⟨fun x y ↦ InverseLimit.ext fun n ↦
    (int_seq_eq_zero (le_refl 2) (fun k ↦ x k) (InverseLimit.bond_proj x) n).trans
      (int_seq_eq_zero (le_refl 2) (fun k ↦ y k) (InverseLimit.bond_proj y) n).symm⟩

/-- The sequential inverse limit of `Topology.quadricIntSeq` consists solely of the zero thread. -/
theorem subsingleton_inverseLimit_quadricIntSeq :
    Subsingleton (InverseLimit quadricIntSeq) :=
  ⟨fun x y ↦ InverseLimit.ext fun n ↦
    (int_seq_eq_zero (by decide) (fun k ↦ x k) (InverseLimit.bond_proj x) n).trans
      (int_seq_eq_zero (by decide) (fun k ↦ y k) (InverseLimit.bond_proj y) n).symm⟩

/-- The sequential inverse limit of the constant tower on `Bool` is nontrivial. -/
theorem nontrivial_inverseLimit_const_bool :
    Nontrivial (InverseLimit (InverseSeq.const Bool)) :=
  inferInstance

/-- The sequential inverse limit of the constant tower on `ℤ` is nontrivial. -/
theorem nontrivial_inverseLimit_const_int :
    Nontrivial (InverseLimit (InverseSeq.const ℤ)) :=
  inferInstance

end RealAndIntTowers

end Topology
