module

public import PaperLib.Computability.LambdaCalculus.ConcurrentGV.Conf

/-!
# Concurrent GV Configuration Reduction Semantics

This module formalizes single-step, multi-step, nonempty-transitive, and indexed `k`-step
reduction on Concurrent GV configurations (`ConcurrentGV.ConfStep`,
`ConcurrentGV.ConfMultiStep`, `ConcurrentGV.ConfPlusStep`, `ConcurrentGV.ConfStepN`),
together with conversion lemmas and a concrete multi-thread channel communication witness.

## Main declarations

- `ConcurrentGV.ConfStep`: single-step configuration reduction `C ⟶C D` (`newChan`, `spawn`,
  `recv`, `case`, `liftC`, `liftM`, `liftSC`).
- `ConcurrentGV.ConfMultiStep`, `ConcurrentGV.ConfPlusStep`, `ConcurrentGV.ConfStepN`:
  reflexive-transitive, transitive, and indexed `k`-step configuration reduction.
- `ConcurrentGV.confStepN_to_multiStep`, `ConcurrentGV.confStepN_to_plusStep`: conversions from
  `ConfStepN` to `ConfMultiStep` and `ConfPlusStep`.
- `ConcurrentGV.exists_confStep`: concrete non-vacuity witness spawning a child thread,
  transmitting `()` across a fresh channel, and reducing to `◆ ()`.
-/

public section

universe u v

namespace ConcurrentGV

/-! ### Configuration Reduction Semantics -/

/-- Single-step reduction `C ⟶C D` on Concurrent GV configurations. -/
inductive ConfStep {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name] :
    Conf Name Label → Conf Name Label → Prop
  /-- `E-New`: `F[new] ⟶C ν(x[ε⟩y) (F[(x, y)])` with `x ≠ y` and `x, y ∉ fn(F) ∪ F.holeBinders`. -/
  | newChan (F : ThreadCtx Name Label) (x y : Name)
      (hxy : x ≠ y) (hx : x ∉ F.fn) (hy : y ∉ F.fn)
      (hxB : x ∉ F.holeBinders) (hyB : y ∉ F.holeBinders) :
      ConfStep (F.fill .newChan) (.res x y [] (F.fill (.pair (.var x) (.var y))))
  /-- `E-Spawn`: `F-hat[spawn (M, N)] ⟶C F-hat[N] ∥ ◇ M`. -/
  | spawn (F : ThreadCtx Name Label) (M N : Term Name Label) (hF : F.HoleNotUnderSub) :
      ConfStep (F.fill (.spawn (.pair M N))) (.par (F.fill N) (.thread .child M))
  /-- `E-Recv`: `ν(x[m⃗, M⟩y) (F-hat[recv y] ∥ C) ⟶C ν(x[m⃗⟩y) (F-hat[(M, y)] ∥ C)`. -/
  | recv (x y : Name) (ms : List (Msg Name Label)) (M : Term Name Label)
      (F : ThreadCtx Name Label) (C : Conf Name Label) (hF : F.HoleNotUnderSub) :
      ConfStep (.res x y (ms ++ [.term M]) (.par (F.fill (.recv (.var y))) C))
        (.res x y ms (.par (F.fill (.pair M (.var y))) C))
  /-- `E-Case`: `(j, Mⱼ) ∈ bs` and `y ∉ F.holeBinders` imply
  `ν(x[m⃗, j⟩y) (F[case y of {i : Mᵢ}] ∥ C) ⟶C ν(x[m⃗⟩y) (F[Mⱼ y] ∥ C)`. -/
  | case (x y : Name) (ms : List (Msg Name Label)) (j : Label)
      (Mⱼ : Term Name Label) (bs : List (Label × Term Name Label)) (hj : (j, Mⱼ) ∈ bs)
      (F : ThreadCtx Name Label) (C : Conf Name Label) (hyB : y ∉ F.holeBinders) :
      ConfStep (.res x y (ms ++ [.label j]) (.par (F.fill (.case (.var y) bs)) C))
        (.res x y ms (.par (F.fill (.app Mⱼ (.var y))) C))
  /-- `E-LiftC`: `C ⟶C C' ⇒ G[C] ⟶C G[C']`. -/
  | liftC (G : ConfCtx Name Label) {C C' : Conf Name Label} (h : ConfStep C C') :
      ConfStep (G.fill C) (G.fill C')
  /-- `E-LiftM`: `M ⟶M M' ⇒ F[M] ⟶C F[M']`. -/
  | liftM (F : ThreadCtx Name Label) {M M' : Term Name Label} (h : TermStep M M') :
      ConfStep (F.fill M) (F.fill M')
  /-- `E-ConfLiftSC`: `C ≡C C' ∧ C' ⟶C D' ∧ D' ≡C D ⇒ C ⟶C D`. -/
  | liftSC {C C' D' D : Conf Name Label} (h₁ : ConfStructCong C C') (h₂ : ConfStep C' D')
      (h₃ : ConfStructCong D' D) : ConfStep C D

/-- Reflexive-transitive closure of configuration reduction `C ⟶C* D`. -/
abbrev ConfMultiStep {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name] :
    Conf Name Label → Conf Name Label → Prop :=
  Relation.ReflTransGen ConfStep

/-- Transitive closure of configuration reduction `C ⟶C+ D` (at least one step). -/
abbrev ConfPlusStep {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name] :
    Conf Name Label → Conf Name Label → Prop :=
  Relation.TransGen ConfStep

/-- Indexed `k`-step configuration reduction `C ⟶C^k D`. -/
inductive ConfStepN {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name] :
    ℕ → Conf Name Label → Conf Name Label → Prop
  | zero (C : Conf Name Label) : ConfStepN 0 C C
  | succ {k : ℕ} {C D E : Conf Name Label} (h₁ : ConfStep C D) (h₂ : ConfStepN k D E) :
      ConfStepN (k + 1) C E

/-- Every `k`-step configuration reduction witnesses multi-step reduction `C ⟶C* D`. -/
theorem confStepN_to_multiStep {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {k : ℕ} {C D : Conf Name Label} (h : ConfStepN k C D) : ConfMultiStep C D := by
  induction h with
  | zero _ => exact Relation.ReflTransGen.refl
  | succ h₁ _ ih => exact Relation.ReflTransGen.head h₁ ih

/-- Every `(k + 1)`-step configuration reduction witnesses nonempty reduction `C ⟶C+ D`. -/
theorem confStepN_to_plusStep {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {k : ℕ} {C D : Conf Name Label} (h : ConfStepN (k + 1) C D) : ConfPlusStep C D := by
  induction k generalizing C with
  | zero =>
    cases h with
    | succ h₁ h₂ =>
      cases h₂
      exact Relation.TransGen.single h₁
  | succ k' ih =>
    cases h with
    | succ h₁ h₂ =>
      exact Relation.TransGen.head h₁ (ih h₂)

/-- Non-vacuity witness instantiating a complete multi-thread channel communication sequence:
spawning a child thread that sends `()` over a freshly created channel, receiving the message
in the main thread, and reducing the entire configuration to `◆ ()`. -/
theorem exists_confStep {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name] :
    ∃ (k : ℕ) (x y z w : Name),
      x ≠ y ∧ z ≠ w ∧
      ConfStepN (k + 1)
        (.thread .main
          (.letPair x y .newChan
            (.app (.lam z (.letPair w z (.recv (.var z)) (.var w)))
              (.spawn
                (.pair (.app (.lam w .unit) (.send (.pair .unit (.var x)))) (.var y))))))
        (.thread .main .unit : Conf Name Label) := by
  set x : Name := freshName ∅
  set y : Name := freshName {x}
  set z : Name := freshName {x, y}
  set w : Name := freshName {x, y, z}
  set u : Name := freshName {x, y, z, w}
  set v : Name := freshName {x, y, z, w, u}
  have hxy : x ≠ y := fun h ↦ freshName_notMem {x} (Finset.mem_singleton.mpr h.symm)
  have hxz : x ≠ z := fun h ↦ freshName_notMem {x, y} (Finset.mem_insert.mpr (Or.inl h.symm))
  have hyz : y ≠ z := fun h ↦ freshName_notMem {x, y}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)))
  have hxw : x ≠ w := fun h ↦ freshName_notMem {x, y, z} (Finset.mem_insert.mpr (Or.inl h.symm))
  have hyw : y ≠ w := fun h ↦ freshName_notMem {x, y, z}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h.symm))))
  have hzw : z ≠ w := fun h ↦ freshName_notMem {x, y, z}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_singleton.mpr h.symm)))))
  have hxu : x ≠ u := fun h ↦ freshName_notMem {x, y, z, w}
    (Finset.mem_insert.mpr (Or.inl h.symm))
  have hyu : y ≠ u := fun h ↦ freshName_notMem {x, y, z, w}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h.symm))))
  have hzu : z ≠ u := fun h ↦ freshName_notMem {x, y, z, w}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inl h.symm))))))
  have hwu : w ≠ u := fun h ↦ freshName_notMem {x, y, z, w}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_singleton.mpr h.symm)))))))
  have hxv : x ≠ v := fun h ↦ freshName_notMem {x, y, z, w, u}
    (Finset.mem_insert.mpr (Or.inl h.symm))
  have hyv : y ≠ v := fun h ↦ freshName_notMem {x, y, z, w, u}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h.symm))))
  have hzv : z ≠ v := fun h ↦ freshName_notMem {x, y, z, w, u}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inl h.symm))))))
  have hwv : w ≠ v := fun h ↦ freshName_notMem {x, y, z, w, u}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_insert.mpr (Or.inl h.symm))))))))
  have huv : u ≠ v := fun h ↦ freshName_notMem {x, y, z, w, u}
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)))))))))
  refine ⟨13, x, y, z, w, hxy, hzw, ?_⟩
  set sendChild : Term Name Label := .app (.lam w .unit) (.send (.pair .unit (.var x)))
  set sendChild' : Term Name Label := .app (.lam w .unit) (.send (.pair .unit (.var u)))
  set recvBody : Term Name Label := .letPair w z (.recv (.var z)) (.var w)
  set recvBody' : Term Name Label := .letPair w z (.recv (.var v)) (.var w)
  set body : Term Name Label := .app (.lam z recvBody) (.spawn (.pair sendChild (.var y)))
  set bodyU : Term Name Label := .app (.lam z recvBody) (.spawn (.pair sendChild' (.var y)))
  set bodyUV : Term Name Label := .app (.lam z recvBody) (.spawn (.pair sendChild' (.var v)))
  set F1 : ThreadCtx Name Label := .thread .main (.letPair x y .hole body)
  have hF1 : F1.fn = ∅ := by
    ext a
    simp [F1, body, recvBody, sendChild]
    tauto
  have s1 : ConfStep (.thread .main (.letPair x y .newChan body))
      (.res u v [] (.thread .main (.letPair x y (.pair (.var u) (.var v)) body))) := by
    simpa [F1] using ConfStep.newChan F1 u v huv (by simp [hF1]) (by simp [hF1])
      (by simp [F1]) (by simp [F1])
  have s2 : ConfStep (.res u v [] (.thread .main (.letPair x y (.pair (.var u) (.var v)) body)))
      (.res u v [] (.thread .main (.esub (.esub body (.var u) x) (.var v) y))) := by
    simpa using ConfStep.liftC (.res u v [] .hole)
      (ConfStep.liftM (.thread .main .hole)
        (.letPair x y (.var u) (.var v) body hxy
          (by simp [hxu]) (by simp [hyu]) (by simp [hxv]) (by simp [hyv])))
  have hsub1 : body.substName x u = bodyU := by
    simp [body, bodyU, recvBody, sendChild, sendChild', Term.substName_eq_substTerm,
      hxy.symm, hxz, hxz.symm, hxw, hxw.symm, hzu, hwu]
  have s3 : ConfStep (.res u v [] (.thread .main (.esub (.esub body (.var u) x) (.var v) y)))
      (.res u v [] (.thread .main (.esub bodyU (.var v) y))) := by
    rw [← hsub1]
    simpa using ConfStep.liftC (.res u v [] .hole)
      (ConfStep.liftM (.thread .main (.esubBody .hole (.var v) y)) (.substName body x u))
  have hsub2 : bodyU.substName y v = bodyUV := by
    simp [bodyU, bodyUV, recvBody, sendChild', Term.substName_eq_substTerm,
      hyz, hyz.symm, hyw, hyw.symm, hzv, hwv, hyu.symm]
  have s4 : ConfStep (.res u v [] (.thread .main (.esub bodyU (.var v) y)))
      (.res u v [] (.thread .main bodyUV)) := by
    rw [← hsub2]
    simpa using ConfStep.liftC (.res u v [] .hole)
      (ConfStep.liftM (.thread .main .hole) (.substName bodyU y v))
  have s5 : ConfStep (.res u v [] (.thread .main bodyUV))
      (.res u v [] (.thread .main (.esub recvBody (.spawn (.pair sendChild' (.var v))) z))) := by
    simpa using ConfStep.liftC (.res u v [] .hole)
      (ConfStep.liftM (.thread .main .hole)
        (.lam z recvBody (.spawn (.pair sendChild' (.var v)))
          (by simp [sendChild', hzu, hzv])))
  have s6 : ConfStep
      (.res u v [] (.thread .main (.esub recvBody (.spawn (.pair sendChild' (.var v))) z)))
      (.res u v [] (.par (.thread .main (.esub recvBody (.var v) z))
        (.thread .child sendChild'))) := by
    simpa using ConfStep.liftC (.res u v [] .hole)
      (.spawn (.thread .main (.esubRep recvBody .hole z)) sendChild' (.var v) (by simp))
  have hsub3 : recvBody.substName z v = recvBody' := by
    simp [recvBody, recvBody', Term.substName_eq_substTerm]
  have s7 : ConfStep
      (.res u v [] (.par (.thread .main (.esub recvBody (.var v) z)) (.thread .child sendChild')))
      (.res u v [] (.par (.thread .main recvBody') (.thread .child sendChild'))) := by
    rw [← hsub3]
    simpa using ConfStep.liftC (.res u v [] (.parL .hole (.thread .child sendChild')))
      (ConfStep.liftM (.thread .main .hole) (.substName recvBody z v))
  have s8 : ConfStep
      (.res u v [] (.par (.thread .main recvBody') (.thread .child sendChild')))
      (.res u v [] (.par (.thread .main recvBody')
        (.thread .child (.esub .unit (.send (.pair .unit (.var u))) w)))) := by
    have hstep : ConfStep
        (.res u v [] (.par (.thread .child sendChild') (.thread .main recvBody')))
        (.res u v [] (.par (.thread .child (.esub .unit (.send (.pair .unit (.var u))) w))
          (.thread .main recvBody'))) := by
      simpa using ConfStep.liftC (.res u v [] (.parL .hole (.thread .main recvBody')))
        (ConfStep.liftM (.thread .child .hole)
          (.lam w .unit (.send (.pair .unit (.var u))) (by simp [hwu])))
    exact .liftSC (.congRes u v [] (.parComm _ _)) hstep (.congRes u v [] (.parComm _ _))
  have s9 : ConfStep
      (.res u v [] (.par (.thread .main recvBody')
        (.thread .child (.esub .unit (.send (.pair .unit (.var u))) w))))
      (.res u v [] (.par (.thread .main recvBody')
        (.thread .child (.esub .unit (.sendp .unit (.var u)) w)))) := by
    have hstep : ConfStep
        (.res u v [] (.par (.thread .child (.esub .unit (.send (.pair .unit (.var u))) w))
          (.thread .main recvBody')))
        (.res u v [] (.par (.thread .child (.esub .unit (.sendp .unit (.var u)) w))
          (.thread .main recvBody'))) := by
      simpa using ConfStep.liftC (.res u v [] (.parL .hole (.thread .main recvBody')))
        (ConfStep.liftM (.thread .child (.esubRep .unit .hole w)) (.send .unit (.var u)))
    exact .liftSC (.congRes u v [] (.parComm _ _)) hstep (.congRes u v [] (.parComm _ _))
  have hsc10 : ConfStructCong
      (.res u v [] (.par (.thread .main recvBody')
        (.thread .child (.esub .unit (.sendp .unit (.var u)) w))))
      (.res u v [.term .unit] (.par (.thread .child (.esub .unit (.var u) w))
        (.thread .main recvBody'))) := by
    simpa using ConfStructCong.trans (.congRes u v [] (.parComm _ _))
      (.sendp u v [] (.thread .child (.esubRep .unit .hole w)) .unit (.thread .main recvBody')
        (by simp))
  have s10 : ConfStep
      (.res u v [] (.par (.thread .main recvBody')
        (.thread .child (.esub .unit (.sendp .unit (.var u)) w))))
      (.res u v [.term .unit] (.par (.thread .main recvBody') (.thread .child .unit))) := by
    have hstep : ConfStep
        (.res u v [.term .unit] (.par (.thread .child (.esub .unit (.var u) w))
          (.thread .main recvBody')))
        (.res u v [.term .unit] (.par (.thread .child .unit) (.thread .main recvBody'))) := by
      simpa using ConfStep.liftC (.res u v [.term .unit] (.parL .hole (.thread .main recvBody')))
        (ConfStep.liftM (.thread .child .hole) (TermStep.substName .unit w u))
    exact .liftSC hsc10 hstep (.congRes u v [.term .unit] (.parComm _ _))
  have s11 : ConfStep
      (.res u v [.term .unit] (.par (.thread .main recvBody') (.thread .child .unit)))
      (.res u v [] (.par (.thread .main (.letPair w z (.pair .unit (.var v)) (.var w)))
        (.thread .child .unit))) := by
    simpa using ConfStep.recv u v [] .unit (.thread .main (.letPair w z .hole (.var w)))
      (.thread .child .unit) (by simp)
  have s12 : ConfStep
      (.res u v [] (.par (.thread .main (.letPair w z (.pair .unit (.var v)) (.var w)))
        (.thread .child .unit)) : Conf Name Label)
      (.res u v [] (.par (.thread .main (.esub (.esub (.var w) .unit w) (.var v) z))
        (.thread .child .unit))) := by
    simpa using ConfStep.liftC (.res u v [] (.parL .hole (.thread .child .unit)))
      (ConfStep.liftM (.thread .main .hole)
        (.letPair w z .unit (.var v) (.var w) hzw.symm
          (by simp) (by simp) (by simp [hwv]) (by simp [hzv])))
  have hsub4 : (Term.esub (.var w) .unit w : Term Name Label).substName z v =
      .esub (.var w) .unit w := by
    simp [Term.substName_eq_substTerm, hzw.symm, hwv]
  have s13 : ConfStep
      (.res u v [] (.par (.thread .main (.esub (.esub (.var w) .unit w) (.var v) z))
        (.thread .child .unit)) : Conf Name Label)
      (.res u v [] (.par (.thread .main (.esub (.var w) .unit w)) (.thread .child .unit))) := by
    have hstep : ConfStep
        (.res u v [] (.par (.thread .main (.esub (.esub (.var w) .unit w) (.var v) z))
          (.thread .child .unit)) : Conf Name Label)
        (.res u v [] (.par
          (.thread .main ((Term.esub (.var w) .unit w : Term Name Label).substName z v))
          (.thread .child .unit))) := by
      simpa using ConfStep.liftC (.res u v [] (.parL .hole (.thread .child .unit)))
        (ConfStep.liftM (.thread .main .hole) (.substName (.esub (.var w) .unit w) z v))
    rwa [hsub4] at hstep
  have hsc14 : ConfStructCong
      (.res u v [] (.par (.thread .main .unit) (.thread .child .unit)) : Conf Name Label)
      (.thread .main .unit) :=
    .trans (.resNil u v _ (by simp) (by simp)) (.parNil _)
  have s14 : ConfStep
      (.res u v [] (.par (.thread .main (.esub (.var w) .unit w)) (.thread .child .unit)) :
        Conf Name Label)
      (.thread .main .unit) := by
    have hstep : ConfStep
        (.res u v [] (.par (.thread .main (.esub (.var w) .unit w)) (.thread .child .unit)) :
          Conf Name Label)
        (.res u v [] (.par (.thread .main .unit) (.thread .child .unit))) := by
      simpa using ConfStep.liftC (.res u v [] (.parL .hole (.thread .child .unit)))
        (ConfStep.liftM (.thread .main .hole) (.nameSubst w .unit))
    exact .liftSC (.refl _) hstep hsc14
  exact .succ s1 (.succ s2 (.succ s3 (.succ s4 (.succ s5 (.succ s6 (.succ s7
    (.succ s8 (.succ s9 (.succ s10 (.succ s11 (.succ s12
      (.succ s13 (.succ s14 (.zero _))))))))))))))

end ConcurrentGV
