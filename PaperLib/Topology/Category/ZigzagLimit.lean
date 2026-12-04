module

public import PaperLib.Topology.Category.LimitMap
public import PaperLib.Topology.Category.ZigzagIso

/-!
# Inverse Limit Homeomorphisms and Separation Witnesses for Zigzag Pro-Isomorphisms

This module formalizes the induced bijections and homeomorphisms between sequential inverse limits
associated to Morita zigzag pro-isomorphisms $Z = (m, n, d, u)$ between countable inverse sequences,
the resulting sequential limit bijections and homeomorphisms for index-shifted truncations and
strictly monotone telescopings, and concrete nontrivial positive and negative separation witnesses
for set-theoretic and topological pro-isomorphism.

## Main declarations

* `Topology.ZigzagIso.toLimitMap` and `Topology.ZigzagIso.invLimitMap`: forward and inverse
  sequential limit maps $\Phi_Z \colon \varprojlim C \to \varprojlim D$ and
  $\Psi_Z \colon \varprojlim D \to \varprojlim C$, shown mutually inverse in
  `Topology.ZigzagIso.invLimitMap_toLimitMap` and `Topology.ZigzagIso.toLimitMap_invLimitMap`.
* `Topology.ZigzagIso.limitEquiv` and `Topology.ZigzagIso.limitHomeomorph`: canonical bijection
  $\varprojlim C \simeq \varprojlim D$ and continuous homeomorphism
  $\varprojlim C \simeq_{\mathrm{t}} \varprojlim D$, with `refl`, `symm`, and `trans` laws.
* `Topology.IsProIso.nonempty_limitEquiv` and `Topology.IsTopProIso.nonempty_limitHomeomorph`:
  (topologically) pro-isomorphic inverse sequences have bijective (homeomorphic) inverse limits.
* `Topology.InverseLimit.equivTruncate`, `Topology.InverseLimit.homeomorphTruncate`,
  `Topology.InverseLimit.equivTelescope`, and `Topology.InverseLimit.homeomorphTelescope`:
  sequential limit bijections and homeomorphisms for `C.truncate p` and `C.telescope m hm`.
* `Topology.halvingQuarteringZigzag` and `Topology.halvingQuarteringHomeomorph`: non-identity
  continuous zigzag pro-isomorphism between `Topology.halvingRealSeq` and
  `Topology.quarteringRealSeq` and the induced homeomorphism between their inverse limits.
* `Topology.not_isProIso_const_of_finite_of_infinite`,
  `Topology.not_isTopProIso_const_of_finite_of_infinite`, `Topology.not_isProIso_const_fin_int`,
  `Topology.not_isTopProIso_const_fin_int`, `Topology.exists_nontrivial_isProIso_ne`,
  `Topology.exists_nontrivial_not_isProIso`, `Topology.exists_nontrivial_isTopProIso_ne`, and
  `Topology.exists_nontrivial_not_isTopProIso`: cardinality obstructions and joint nontrivial
  positive and negative separation witnesses for `Topology.IsProIso` and `Topology.IsTopProIso`.
-/

@[expose] public section

namespace Topology

universe u v w

namespace ZigzagIso

section LimitEquiv

variable {C : InverseSeq.{u}} {D : InverseSeq.{v}} {E : InverseSeq.{w}}

/-- Forward sequential limit map $\Phi_Z \colon \varprojlim C \to \varprojlim D$ induced by a
Morita zigzag pro-isomorphism `Z`, with $j$-th coordinate $g_{j, n(j)}(d_j(x_{m(j)}))$. -/
def toLimitMap (Z : ZigzagIso C D) (x : InverseLimit C) : InverseLimit D :=
  Z.toLadderHom.toLimitMap x

/-- Definitional unfolding of `Topology.ZigzagIso.toLimitMap`. -/
lemma toLimitMap_def (Z : ZigzagIso C D) : Z.toLimitMap = Z.toLadderHom.toLimitMap := rfl

@[simp, grind =]
lemma toLimitMap_apply (Z : ZigzagIso C D) (x : InverseLimit C) (j : ℕ) :
    Z.toLimitMap x j =
      D.bondingMap j (Z.n j) (Z.strictMono_n.id_le j) (Z.d j (x (Z.m j))) := rfl

/-- At target index $n(k)$, the forward sequential limit map satisfies
$\Phi_Z(x)_{n(k)} = d_k(x_{m(k)})$. -/
lemma toLimitMap_apply_n (Z : ZigzagIso C D) (x : InverseLimit C) (k : ℕ) :
    Z.toLimitMap x (Z.n k) = Z.d k (x (Z.m k)) :=
  Z.toLadderHom.toLimitMap_apply_n x k

/-- Inverse sequential limit map $\Psi_Z \colon \varprojlim D \to \varprojlim C$ induced by a
Morita zigzag pro-isomorphism `Z`, defined as `Z.symm.toLimitMap`. -/
def invLimitMap (Z : ZigzagIso C D) (y : InverseLimit D) : InverseLimit C :=
  Z.symm.toLimitMap y

/-- Definitional unfolding of `Topology.ZigzagIso.invLimitMap`. -/
lemma invLimitMap_def (Z : ZigzagIso C D) : Z.invLimitMap = Z.symm.toLimitMap := rfl

@[simp, grind =]
lemma invLimitMap_apply (Z : ZigzagIso C D) (y : InverseLimit D) (i : ℕ) :
    Z.invLimitMap y i =
      C.bondingMap i (Z.m i) (Z.strictMono_m.id_le i) (Z.u i (y (Z.n (i + 1)))) := rfl

/-- Left inverse law $\Psi_Z(\Phi_Z(x)) = x$ on `Topology.InverseLimit C`. -/
@[simp, grind =]
lemma invLimitMap_toLimitMap (Z : ZigzagIso C D) (x : InverseLimit C) :
    Z.invLimitMap (Z.toLimitMap x) = x := by
  ext i
  have hi : i ≤ Z.m i := Z.strictMono_m.id_le i
  have hmi : Z.m i ≤ Z.m (i + 1) := le_of_lt (Z.strictMono_m (Nat.lt_succ_self i))
  rw [invLimitMap_apply, Z.toLimitMap_apply_n x (i + 1), Z.u_comp_d i (x (Z.m (i + 1))),
    C.bondingMap_comp hi hmi, InverseLimit.bondingMap_proj]

/-- Right inverse law $\Phi_Z(\Psi_Z(y)) = y$ on `Topology.InverseLimit D`. -/
@[simp, grind =]
lemma toLimitMap_invLimitMap (Z : ZigzagIso C D) (y : InverseLimit D) :
    Z.toLimitMap (Z.invLimitMap y) = y := by
  ext j
  have hj : j ≤ Z.n j := Z.strictMono_n.id_le j
  have hnj : Z.n j ≤ Z.n (j + 1) := le_of_lt (Z.strictMono_n (Nat.lt_succ_self j))
  have heval : Z.invLimitMap y (Z.m j) = Z.u j (y (Z.n (j + 1))) :=
    Z.symm.toLimitMap_apply_n y j
  rw [toLimitMap_apply, heval, Z.d_comp_u j (y (Z.n (j + 1))),
    D.bondingMap_comp hj hnj, InverseLimit.bondingMap_proj]

/-- Canonical bijection $\varprojlim C \simeq \varprojlim D$ between sequential inverse limits
induced by a Morita zigzag pro-isomorphism `Z : ZigzagIso C D`. -/
def limitEquiv (Z : ZigzagIso C D) : InverseLimit C ≃ InverseLimit D where
  toFun := Z.toLimitMap
  invFun := Z.invLimitMap
  left_inv := Z.invLimitMap_toLimitMap
  right_inv := Z.toLimitMap_invLimitMap

/-- Definitional unfolding of `Topology.ZigzagIso.limitEquiv`. -/
lemma limitEquiv_def (Z : ZigzagIso C D) :
    Z.limitEquiv =
      { toFun := Z.toLimitMap
        invFun := Z.invLimitMap
        left_inv := Z.invLimitMap_toLimitMap
        right_inv := Z.toLimitMap_invLimitMap } := rfl

@[simp, grind =]
lemma limitEquiv_apply (Z : ZigzagIso C D) (x : InverseLimit C) :
    Z.limitEquiv x = Z.toLimitMap x := rfl

@[simp, grind =]
lemma limitEquiv_symm_apply (Z : ZigzagIso C D) (y : InverseLimit D) :
    Z.limitEquiv.symm y = Z.invLimitMap y := rfl

/-- The reflexive zigzag pro-isomorphism on `C` induces `Equiv.refl` on
`Topology.InverseLimit C`. -/
@[simp, grind =]
lemma refl_limitEquiv (C : InverseSeq.{u}) :
    (ZigzagIso.refl C).limitEquiv = Equiv.refl (InverseLimit C) := by
  ext x j
  simp

/-- The shifted dual `Z.symm` induces the inverse equivalence `Z.limitEquiv.symm`. -/
@[simp, grind =]
lemma symm_limitEquiv (Z : ZigzagIso C D) : Z.symm.limitEquiv = Z.limitEquiv.symm :=
  Equiv.ext fun _ ↦ rfl

/-- Interleaved composition of zigzag pro-isomorphisms induces composition of forward sequential
limit maps: `(Z₁.trans Z₂).toLimitMap = Z₂.toLimitMap ∘ Z₁.toLimitMap`. -/
lemma trans_toLimitMap (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E) :
    (Z₁.trans Z₂).toLimitMap = Z₂.toLimitMap ∘ Z₁.toLimitMap := by
  funext x
  refine InverseLimit.ext fun r ↦ ?_
  let j := transTargetStep Z₂.m Z₁.n r
  have hr_nj : r ≤ Z₂.n j := (Z₁.trans Z₂).strictMono_n.id_le r
  have hlhs : (Z₁.trans Z₂).toLimitMap x r =
      E.bondingMap r (Z₂.n j) hr_nj (Z₂.d j (Z₁.toLimitMap x (Z₂.m j))) := rfl
  rw [Function.comp_apply, hlhs, ← Z₂.toLimitMap_apply_n (Z₁.toLimitMap x) j,
    InverseLimit.bondingMap_proj]

/-- Interleaved composition of zigzag pro-isomorphisms induces `Equiv.trans` on sequential inverse
limits. -/
@[simp, grind =]
lemma trans_limitEquiv (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E) :
    (Z₁.trans Z₂).limitEquiv = Z₁.limitEquiv.trans Z₂.limitEquiv :=
  Equiv.ext (congrFun (Z₁.trans_toLimitMap Z₂))

end LimitEquiv

section LimitHomeomorph

variable {C : InverseSeq.{u}} {D : InverseSeq.{v}}
  [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]

/-- Continuity of `Topology.ZigzagIso.toLimitMap` when all single-step bonding maps of `D` and all
downwards level maps $d_k$ of `Z` are continuous. -/
lemma continuous_toLimitMap (Z : ZigzagIso C D) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (Z.d k)) : Continuous Z.toLimitMap :=
  Z.toLadderHom.continuous_toLimitMap hD hd

/-- Continuity of `Topology.ZigzagIso.invLimitMap` when all single-step bonding maps of `C` and all
upwards level maps $u_k$ of `Z` are continuous. -/
lemma continuous_invLimitMap (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n))
    (hu : ∀ k, Continuous (Z.u k)) : Continuous Z.invLimitMap :=
  Z.symm.continuous_toLimitMap hC hu

/-- Canonical homeomorphism $\varprojlim C \simeq_{\mathrm{t}} \varprojlim D$ between sequential
inverse limits induced by a continuous Morita zigzag pro-isomorphism `Z : ZigzagIso C D`. -/
def limitHomeomorph (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n))
    (hD : ∀ n, Continuous (D.bond n)) (hd : ∀ k, Continuous (Z.d k))
    (hu : ∀ k, Continuous (Z.u k)) : InverseLimit C ≃ₜ InverseLimit D where
  toEquiv := Z.limitEquiv
  continuous_toFun := Z.continuous_toLimitMap hD hd
  continuous_invFun := Z.continuous_invLimitMap hC hu

/-- Definitional unfolding of `Topology.ZigzagIso.limitHomeomorph`. -/
lemma limitHomeomorph_def (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n))
    (hD : ∀ n, Continuous (D.bond n)) (hd : ∀ k, Continuous (Z.d k))
    (hu : ∀ k, Continuous (Z.u k)) :
    Z.limitHomeomorph hC hD hd hu =
      { toEquiv := Z.limitEquiv
        continuous_toFun := Z.continuous_toLimitMap hD hd
        continuous_invFun := Z.continuous_invLimitMap hC hu } := rfl

@[simp, grind =]
lemma limitHomeomorph_apply (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n))
    (hD : ∀ n, Continuous (D.bond n)) (hd : ∀ k, Continuous (Z.d k))
    (hu : ∀ k, Continuous (Z.u k)) (x : InverseLimit C) :
    Z.limitHomeomorph hC hD hd hu x = Z.toLimitMap x := rfl

@[simp, grind =]
lemma limitHomeomorph_symm_apply (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n))
    (hD : ∀ n, Continuous (D.bond n)) (hd : ∀ k, Continuous (Z.d k))
    (hu : ∀ k, Continuous (Z.u k)) (y : InverseLimit D) :
    (Z.limitHomeomorph hC hD hd hu).symm y = Z.invLimitMap y := rfl

end LimitHomeomorph

end ZigzagIso

section ProIsoLimits

/-- Pro-isomorphic inverse sequences `C` and `D` have bijective sequential inverse limits. -/
theorem IsProIso.nonempty_limitEquiv {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    (h : IsProIso C D) : Nonempty (InverseLimit C ≃ InverseLimit D) := by
  obtain ⟨Z⟩ := isProIso_iff.mp h
  exact ⟨Z.limitEquiv⟩

/-- Topologically pro-isomorphic inverse sequences `C` and `D` have homeomorphic sequential inverse
limits. -/
theorem IsTopProIso.nonempty_limitHomeomorph {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (h : IsTopProIso C D) : Nonempty (InverseLimit C ≃ₜ InverseLimit D) := by
  obtain ⟨Z, hZ⟩ := isTopProIso_iff.mp h
  obtain ⟨hC, hD, hd, hu⟩ := (ZigzagIso.isContinuous_iff Z).mp hZ
  exact ⟨Z.limitHomeomorph hC hD hd hu⟩

end ProIsoLimits

namespace InverseLimit

section TruncateAndTelescope

/-- Canonical bijection $\varprojlim C \simeq \varprojlim C_{\ge p}$ between the sequential inverse
limit of `C` and that of its $p$-truncation `C.truncate p`. -/
def equivTruncate (C : InverseSeq.{u}) (p : ℕ) :
    InverseLimit C ≃ InverseLimit (C.truncate p) :=
  (ZigzagIso.truncate C p).limitEquiv

/-- Definitional unfolding of `Topology.InverseLimit.equivTruncate`. -/
lemma equivTruncate_def (C : InverseSeq.{u}) (p : ℕ) :
    equivTruncate C p = (ZigzagIso.truncate C p).limitEquiv := rfl

@[simp, grind =]
lemma equivTruncate_apply (C : InverseSeq.{u}) (p : ℕ) (x : InverseLimit C) (k : ℕ) :
    equivTruncate C p x k = x (p + k) := by
  rw [equivTruncate_def, ZigzagIso.limitEquiv_apply, ZigzagIso.toLimitMap_apply]
  simp

@[simp, grind =]
lemma equivTruncate_symm_apply (C : InverseSeq.{u}) (p : ℕ)
    (y : InverseLimit (C.truncate p)) (i : ℕ) :
    (equivTruncate C p).symm y i = C.bondingMap i (p + i) (Nat.le_add_left i p) (y i) := by
  rw [equivTruncate_def, ZigzagIso.limitEquiv_symm_apply, ZigzagIso.invLimitMap_apply]
  exact congrArg (C.bondingMap i (p + i) (Nat.le_add_left i p)) (bond_proj y i)

/-- Canonical homeomorphism $\varprojlim C \simeq_{\mathrm{t}} \varprojlim C_{\ge p}$ between the
sequential inverse limit of a continuous inverse sequence `C` and that of `C.truncate p`. -/
def homeomorphTruncate (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (p : ℕ) :
    InverseLimit C ≃ₜ InverseLimit (C.truncate p) :=
  (ZigzagIso.truncate C p).limitHomeomorph hC (C.continuous_truncate_bond hC p)
    (fun _ ↦ continuous_id) (fun k ↦ hC (p + k))

/-- Definitional unfolding of `Topology.InverseLimit.homeomorphTruncate`. -/
lemma homeomorphTruncate_def (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (p : ℕ) :
    homeomorphTruncate C hC p =
      (ZigzagIso.truncate C p).limitHomeomorph hC (C.continuous_truncate_bond hC p)
        (fun _ ↦ continuous_id) (fun k ↦ hC (p + k)) := rfl

@[simp, grind =]
lemma homeomorphTruncate_apply (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (p : ℕ) (x : InverseLimit C) :
    homeomorphTruncate C hC p x = equivTruncate C p x := rfl

@[simp, grind =]
lemma homeomorphTruncate_symm_apply (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (p : ℕ) (y : InverseLimit (C.truncate p)) :
    (homeomorphTruncate C hC p).symm y = (equivTruncate C p).symm y := rfl

/-- Canonical bijection $\varprojlim C \simeq \varprojlim C^{(m)}$ between the sequential inverse
limit of `C` and that of its telescoping `C.telescope m hm`. -/
def equivTelescope (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) :
    InverseLimit C ≃ InverseLimit (C.telescope m hm) :=
  (ZigzagIso.telescope C m hm).limitEquiv

/-- Definitional unfolding of `Topology.InverseLimit.equivTelescope`. -/
lemma equivTelescope_def (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) :
    equivTelescope C m hm = (ZigzagIso.telescope C m hm).limitEquiv := rfl

@[simp, grind =]
lemma equivTelescope_apply (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m)
    (x : InverseLimit C) (k : ℕ) :
    equivTelescope C m hm x k = x (m k) := by
  rw [equivTelescope_def, ZigzagIso.limitEquiv_apply, ZigzagIso.toLimitMap_apply]
  simp

@[simp, grind =]
lemma equivTelescope_symm_apply (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m)
    (y : InverseLimit (C.telescope m hm)) (i : ℕ) :
    (equivTelescope C m hm).symm y i = C.bondingMap i (m i) (hm.id_le i) (y i) := by
  rw [equivTelescope_def, ZigzagIso.limitEquiv_symm_apply, ZigzagIso.invLimitMap_apply]
  exact congrArg (C.bondingMap i (m i) (hm.id_le i)) (bond_proj y i)

/-- Canonical homeomorphism $\varprojlim C \simeq_{\mathrm{t}} \varprojlim C^{(m)}$ between the
sequential inverse limit of a continuous inverse sequence `C` and that of `C.telescope m hm`. -/
def homeomorphTelescope (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (m : ℕ → ℕ) (hm : StrictMono m) :
    InverseLimit C ≃ₜ InverseLimit (C.telescope m hm) :=
  (ZigzagIso.telescope C m hm).limitHomeomorph hC (C.continuous_telescope_bond hC m hm)
    (fun _ ↦ continuous_id)
    (fun k ↦ C.continuous_bondingMap hC (le_of_lt (hm (Nat.lt_succ_self k))))

/-- Definitional unfolding of `Topology.InverseLimit.homeomorphTelescope`. -/
lemma homeomorphTelescope_def (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (m : ℕ → ℕ) (hm : StrictMono m) :
    homeomorphTelescope C hC m hm =
      (ZigzagIso.telescope C m hm).limitHomeomorph hC (C.continuous_telescope_bond hC m hm)
        (fun _ ↦ continuous_id)
        (fun k ↦ C.continuous_bondingMap hC (le_of_lt (hm (Nat.lt_succ_self k)))) := rfl

@[simp, grind =]
lemma homeomorphTelescope_apply (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (m : ℕ → ℕ) (hm : StrictMono m) (x : InverseLimit C) :
    homeomorphTelescope C hC m hm x = equivTelescope C m hm x := rfl

@[simp, grind =]
lemma homeomorphTelescope_symm_apply (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (m : ℕ → ℕ) (hm : StrictMono m)
    (y : InverseLimit (C.telescope m hm)) :
    (homeomorphTelescope C hC m hm).symm y = (equivTelescope C m hm).symm y := rfl

end TruncateAndTelescope

end InverseLimit

section WitnessesAndSeparations

/-- Non-identity Morita zigzag pro-isomorphism between the distinct real towers
`Topology.halvingRealSeq` and `Topology.quarteringRealSeq`, with $m(k) = 2k$, $n(k) = k$,
$d_k(x) = 3x$, and $u_k(y) = y / 12$. -/
noncomputable def halvingQuarteringZigzag : ZigzagIso halvingRealSeq quarteringRealSeq where
  m k := 2 * k
  n k := k
  d _ x := 3 * x
  u _ y := y / 12
  strictMono_m := strictMono_mul_two
  strictMono_n := strictMono_id
  u_comp_d k x := by
    have hrhs : halvingRealSeq.bondingMap (2 * k) (2 * (k + 1))
        (le_of_lt (strictMono_mul_two (Nat.lt_succ_self k))) x = x / 4 := by
      have h1 := halvingRealSeq.bondingMap_succ_right (Nat.le_succ (2 * k)) x
      have h2 := halvingRealSeq.bondingMap_succ (2 * k) (halvingRealSeq.bond (2 * k + 1) x)
      have hbond : halvingRealSeq.bond (2 * k) (halvingRealSeq.bond (2 * k + 1) x) =
          (x / 2) / 2 := rfl
      exact (h1.trans h2).trans (hbond.trans (by ring))
    rw [hrhs]
    ring
  d_comp_u k y := by
    rw [quarteringRealSeq.bondingMap_succ k y]
    change (3 : ℝ) * (y / 12) = y / 4
    ring

/-- Definitional characterization of `Topology.halvingQuarteringZigzag` by its index sequences and
downwards and upwards level maps. -/
lemma halvingQuarteringZigzag_def :
    halvingQuarteringZigzag.m = (fun k ↦ 2 * k) ∧
      halvingQuarteringZigzag.n = (fun k ↦ k) ∧
      (∀ (k : ℕ) (x : ℝ), halvingQuarteringZigzag.d k x = 3 * x) ∧
      (∀ (k : ℕ) (y : ℝ), halvingQuarteringZigzag.u k y = y / 12) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =]
lemma halvingQuarteringZigzag_m (k : ℕ) : halvingQuarteringZigzag.m k = 2 * k := rfl

@[simp, grind =]
lemma halvingQuarteringZigzag_n (k : ℕ) : halvingQuarteringZigzag.n k = k := rfl

@[simp, grind =]
lemma halvingQuarteringZigzag_d (k : ℕ) (x : ℝ) : halvingQuarteringZigzag.d k x = 3 * x := rfl

@[simp, grind =]
lemma halvingQuarteringZigzag_u (k : ℕ) (y : ℝ) : halvingQuarteringZigzag.u k y = y / 12 := rfl

/-- Witness that `Topology.halvingQuarteringZigzag` has a non-identity source index map
($m(1) = 2 \neq 1$). -/
theorem halvingQuarteringZigzag_m_one_ne_one : halvingQuarteringZigzag.m 1 ≠ 1 := by
  simp

/-- Every downwards level map $x \mapsto 3x$ of `Topology.halvingQuarteringZigzag` is continuous. -/
lemma continuous_halvingQuarteringZigzag_d (k : ℕ) :
    Continuous (halvingQuarteringZigzag.d k) := by
  change Continuous fun x : ℝ ↦ 3 * x
  fun_prop

/-- Every upwards level map $y \mapsto y / 12$ of `Topology.halvingQuarteringZigzag` is
continuous. -/
lemma continuous_halvingQuarteringZigzag_u (k : ℕ) :
    Continuous (halvingQuarteringZigzag.u k) := by
  change Continuous fun y : ℝ ↦ y / 12
  fun_prop

/-- `Topology.halvingQuarteringZigzag` is a continuous Morita zigzag pro-isomorphism on `ℝ`. -/
theorem isContinuous_halvingQuarteringZigzag : halvingQuarteringZigzag.IsContinuous :=
  (ZigzagIso.isContinuous_iff halvingQuarteringZigzag).mpr
    ⟨continuous_halvingRealSeq_bond, continuous_quarteringRealSeq_bond,
      continuous_halvingQuarteringZigzag_d, continuous_halvingQuarteringZigzag_u⟩

/-- The distinct real towers `Topology.halvingRealSeq` and `Topology.quarteringRealSeq` are
pro-isomorphic. -/
theorem isProIso_halvingRealSeq_quarteringRealSeq :
    IsProIso halvingRealSeq quarteringRealSeq :=
  (isProIso_iff (C := halvingRealSeq) (D := quarteringRealSeq)).mpr ⟨halvingQuarteringZigzag⟩

/-- The distinct real towers `Topology.halvingRealSeq` and `Topology.quarteringRealSeq` are
topologically pro-isomorphic under the standard Euclidean topology on `ℝ`. -/
theorem isTopProIso_halvingRealSeq_quarteringRealSeq :
    IsTopProIso halvingRealSeq quarteringRealSeq :=
  (isTopProIso_iff (C := halvingRealSeq) (D := quarteringRealSeq)).mpr
    ⟨halvingQuarteringZigzag, isContinuous_halvingQuarteringZigzag⟩

/-- Concrete homeomorphism between the sequential inverse limits of `Topology.halvingRealSeq` and
`Topology.quarteringRealSeq` induced by `Topology.halvingQuarteringZigzag`. -/
noncomputable def halvingQuarteringHomeomorph :
    InverseLimit halvingRealSeq ≃ₜ InverseLimit quarteringRealSeq :=
  halvingQuarteringZigzag.limitHomeomorph
    continuous_halvingRealSeq_bond continuous_quarteringRealSeq_bond
    continuous_halvingQuarteringZigzag_d continuous_halvingQuarteringZigzag_u

/-- Definitional unfolding of `Topology.halvingQuarteringHomeomorph`. -/
lemma halvingQuarteringHomeomorph_def :
    halvingQuarteringHomeomorph =
      halvingQuarteringZigzag.limitHomeomorph
        continuous_halvingRealSeq_bond continuous_quarteringRealSeq_bond
        continuous_halvingQuarteringZigzag_d continuous_halvingQuarteringZigzag_u := rfl

@[simp, grind =]
lemma halvingQuarteringHomeomorph_apply (x : InverseLimit halvingRealSeq) :
    halvingQuarteringHomeomorph x = halvingQuarteringZigzag.toLimitMap x := rfl

@[simp, grind =]
lemma halvingQuarteringHomeomorph_symm_apply (y : InverseLimit quarteringRealSeq) :
    halvingQuarteringHomeomorph.symm y = halvingQuarteringZigzag.invLimitMap y := rfl

/-- Constant inverse sequences on a finite type `α` and an infinite type `β` are not
pro-isomorphic, because their sequential inverse limits have incompatible cardinalities. -/
theorem not_isProIso_const_of_finite_of_infinite {α : Type u} {β : Type v}
    [Finite α] [Infinite β] :
    ¬ IsProIso (InverseSeq.const α) (InverseSeq.const β) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_limitEquiv
  let eqv : β ≃ α :=
    (InverseLimit.equivConst β).symm.trans (e.symm.trans (InverseLimit.equivConst α))
  exact Infinite.not_finite (Finite.of_injective eqv eqv.injective)

/-- Constant inverse sequences on a finite topological space `α` and an infinite topological space
`β` are not topologically pro-isomorphic for any topologies on `α` and `β`. -/
theorem not_isTopProIso_const_of_finite_of_infinite {α : Type u} {β : Type v}
    [Finite α] [Infinite β] [TopologicalSpace α] [TopologicalSpace β] :
    ¬ IsTopProIso (InverseSeq.const α) (InverseSeq.const β) :=
  fun h ↦ not_isProIso_const_of_finite_of_infinite h.to_isProIso

/-- Constant inverse sequences on the nontrivial carriers `Fin 2` and `ℤ` are not
pro-isomorphic. -/
theorem not_isProIso_const_fin_int :
    ¬ IsProIso (InverseSeq.const (Fin 2)) (InverseSeq.const ℤ) :=
  not_isProIso_const_of_finite_of_infinite

/-- Constant inverse sequences on `Fin 2` and `ℤ` (equipped with their discrete topologies) are not
topologically pro-isomorphic. -/
theorem not_isTopProIso_const_fin_int :
    ¬ IsTopProIso (InverseSeq.const (Fin 2)) (InverseSeq.const ℤ) :=
  not_isTopProIso_const_of_finite_of_infinite

/-- Joint non-vacuity witness for `Topology.IsProIso`: there exist distinct inverse sequences with
nontrivial sequential inverse limits that are pro-isomorphic. -/
theorem exists_nontrivial_isProIso_ne :
    ∃ C D : InverseSeq.{0},
      Nontrivial (InverseLimit C) ∧ Nontrivial (InverseLimit D) ∧ C ≠ D ∧ IsProIso C D :=
  ⟨halvingRealSeq, quarteringRealSeq, nontrivial_inverseLimit_halvingRealSeq,
    nontrivial_inverseLimit_quarteringRealSeq, halvingRealSeq_ne_quarteringRealSeq,
    isProIso_halvingRealSeq_quarteringRealSeq⟩

/-- Joint non-tautology witness for `Topology.IsProIso`: there exist inverse sequences with
nontrivial sequential inverse limits that are not pro-isomorphic. -/
theorem exists_nontrivial_not_isProIso :
    ∃ C D : InverseSeq.{0},
      Nontrivial (InverseLimit C) ∧ Nontrivial (InverseLimit D) ∧ ¬ IsProIso C D :=
  ⟨InverseSeq.const (Fin 2), InverseSeq.const ℤ,
    (InverseLimit.equivConst (Fin 2)).nontrivial,
    (InverseLimit.equivConst ℤ).nontrivial,
    not_isProIso_const_fin_int⟩

/-- Joint non-vacuity witness for `Topology.IsTopProIso`: there exist distinct topological inverse
sequences with nontrivial sequential inverse limits that are topologically pro-isomorphic. -/
theorem exists_nontrivial_isTopProIso_ne :
    ∃ (C D : InverseSeq.{0}) (tC : ∀ n, TopologicalSpace (C.obj n))
      (tD : ∀ n, TopologicalSpace (D.obj n)),
      Nontrivial (InverseLimit C) ∧ Nontrivial (InverseLimit D) ∧
        C ≠ D ∧ @IsTopProIso C D tC tD :=
  ⟨halvingRealSeq, quarteringRealSeq, inferInstance, inferInstance,
    nontrivial_inverseLimit_halvingRealSeq, nontrivial_inverseLimit_quarteringRealSeq,
    halvingRealSeq_ne_quarteringRealSeq, isTopProIso_halvingRealSeq_quarteringRealSeq⟩

/-- Joint non-tautology witness for `Topology.IsTopProIso`: there exist continuous topological
inverse sequences with nontrivial sequential inverse limits that are not topologically
pro-isomorphic. -/
theorem exists_nontrivial_not_isTopProIso :
    ∃ (C D : InverseSeq.{0}) (tC : ∀ n, TopologicalSpace (C.obj n))
      (tD : ∀ n, TopologicalSpace (D.obj n)),
      (∀ n, @Continuous (C.obj (n + 1)) (C.obj n) (tC (n + 1)) (tC n) (C.bond n)) ∧
        (∀ n, @Continuous (D.obj (n + 1)) (D.obj n) (tD (n + 1)) (tD n) (D.bond n)) ∧
        Nontrivial (InverseLimit C) ∧ Nontrivial (InverseLimit D) ∧
        ¬ @IsTopProIso C D tC tD :=
  ⟨InverseSeq.const (Fin 2), InverseSeq.const ℤ, inferInstance, inferInstance,
    fun _ ↦ continuous_id, fun _ ↦ continuous_id,
    (InverseLimit.equivConst (Fin 2)).nontrivial,
    (InverseLimit.equivConst ℤ).nontrivial,
    not_isTopProIso_const_fin_int⟩

end WitnessesAndSeparations

end Topology
