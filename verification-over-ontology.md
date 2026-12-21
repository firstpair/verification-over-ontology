# Verification over Ontology

*What AI agents should have to prove before they act*

**Alexy Khrabrov** with Codex Astra 6.3<br>
<small>[chiefscientist.org](https://chiefscientist.org/)</small>

White paper · 20 December 2026

## Executive summary

Two purchasing agents share a $10,000 budget. One orders $6,000 of equipment. The other orders $5,000 of supplies. Both agents name approved vendors, hold valid credentials and see the full balance. Each can show why its order fits. Together they commit $1,000 more than anyone authorized.

**Start with the guarantee the person delegating authority expects.** For a spending cap, the organization must show that every sequence of commitments stays within budget. Then it must make the purchasing system enforce the conditions under which that statement holds.

An ontology can tell both agents which budget they share. A proof can establish that a particular update rule preserves the cap. A transaction can ensure that each decision uses the result of the previous one. The person responsible for the budget needs evidence of all three.

### Recommendation

Before investing in a comprehensive ontology, formalize the actions that commit resources. Reuse shared vocabularies where teams disagree about meaning. Verify the service that holds the credentials and places orders.

This paper develops that argument through a purchasing policy checked in Lean and AnTT, a counterexample to its use on stale data, and a design for giving people an auditable account of an agent’s actions.

<!-- page -->

## The Semantic Web already imagined proofs

In 2001, Tim Berners-Lee, James Hendler and Ora Lassila imagined a computer asking a Web service for a proof of its answer. That detail is worth recovering. The original Semantic Web vision gave machines a way to challenge one another’s claims. An agent with purchasing authority adds a deadline to that exchange. The challenge has to succeed before the order becomes binding. [1]

### Three questions about a purchase

| Question | Useful instrument | What a successful check establishes |
| --- | --- | --- |
| Do both vendor records refer to the same supplier? | Ontology and identity evidence | The accepted facts and identity rules identify one supplier. |
| Does this order include the required approval fields? | Graph validation, such as SHACL | The submitted graph satisfies the selected constraints. |
| Can a sequence of orders exceed the cap? | Transition model and proof | Every modeled execution from an allowed starting state respects the bound. |

The Web Ontology Language (OWL) already has formal semantics. Its open-world assumption lets a missing fact remain unknown. A requirement that every order have an approver can be consistent with a graph that names none. A gate that needs an identifiable approver should demand evidence and defer the purchase when it is missing. The Shapes Constraint Language (SHACL) can check for the required field. Authenticating the approval is a separate job. [2, 3]

### Where richer logic helps

OWL 2 DL restricts what authors can express so that core reasoning problems remain decidable. For large shared catalogs, automated classification is a good reason to accept those limits. In the dependent type theories of Lean and AnTT, authors can define an executable update, quantify over lists of arbitrary length and prove a property by induction. No algorithm can decide every proof obligation these languages can express. [4, 5, 6]

A team starting from scratch can define its domain directly in types and predicates. A team that already exchanges supplier data across firms has a reason to keep its ontology. Both can begin verification with the same question about commitments.

<!-- page -->

## A budget rule small enough to inspect

Fix a cap for one budget and one accounting period. Let `used` count all commitments against it, including reservations. Amounts are nonnegative whole units in a single currency. The model processes one request at a time, with no refunds, limit changes or outside writers. A zero request has no effect.

In Lean, `step` computes the new total and `run` processes a list of requests in order.

```lean
def step (cap used amount : Nat) : Nat :=
  if used + amount ≤ cap then used + amount else used

theorem step_safe (cap used amount : Nat) (h : used ≤ cap) :
    step cap used amount ≤ cap := by
  unfold step
  split
  · assumption
  · exact h

def run (cap used : Nat) : List Nat → Nat
  | [] => used
  | x :: xs => run cap (step cap used x) xs

theorem run_safe (cap used : Nat) (xs : List Nat) (h : used ≤ cap) :
    run cap used xs ≤ cap := by
  induction xs generalizing used with
  | nil => exact h
  | cons x xs ih => exact ih _ (step_safe cap used x h)
```

### Why the proof works

The empty list preserves the initial bound. Each step either adds an amount that fits or keeps the old total. By induction, the remaining requests preserve the bound from that new starting point. Every finite prefix is itself a list, so the bound holds after every step.

### Why the bound alone is too weak

Rejecting every order would preserve the cap. The companion proofs also show that **every request that fits adds exactly its amount and every excess request leaves the total unchanged.** These rules exclude a system that refuses to spend.

An unchanged total can mean a refusal or an accepted zero. A real service should also return a decision and reason and prove that they agree with the update.

<!-- page -->

## Two correct decisions can overspend

Consider the two orders again. The result depends on whether each decision sees what the other has reserved. The last row below deliberately violates the serial execution assumption. Both local calculations are valid.

| Execution | Request A | Request B | Committed |
| --- | --- | --- | --- |
| Equipment first | $6,000 fits | $5,000 refused | $6,000 |
| Supplies first | $5,000 fits | $6,000 refused | $5,000 |
| Exact fit | $6,000 fits | $4,000 fits | $10,000 |
| Both read zero | $6,000 fits | $5,000 fits | $11,000 |

The last row evaluates two separate calls to `step` from the same starting balance and adds their commitments. In `run`, the second call would have received the first call’s result. To apply the theorem, the system must make the two buyers observe that ordering.

### Make the reservation authoritative

Have the service read the current total and reserve the requested amount in one transaction. For example, let the write succeed only if the budget version still matches the version the service read. If the write loses a race, reload the state and decide again. Every writer, including a person entering a manual order, must honor the same rule.

Sending an order to a supplier introduces a second failure point. If the supplier receives the order but the reply is lost, keep the reservation pending. Reuse the same order identifier on a retry only where the supplier guarantees that it processes that identifier only once. Otherwise reconcile the outcome before trying again or releasing funds.

### What remains to prove

The next theorem would show that each concurrent execution corresponds to an allowed serial history with the same observable commitments. This is a refinement obligation. It covers matters the arithmetic example omits, including crash recovery and retries.

Even perfect serialization leaves a choice. Equipment wins in one order and supplies win in the other. If medical supplies must take priority, someone must specify that rule. Budget safety alone cannot choose the better outcome.

<!-- page -->

## Proof-carrying agency

A purchasing agent should be free to search catalogs, compare offers and revise a plan. The organization can reserve the power to place orders for a much smaller service. That service holds the supplier credentials and accepts a proposal only through a checked interface. Giving the agent another route to the supplier defeats the design.

### How a request becomes a commitment

| Stage | Responsibility | Evidence produced |
| --- | --- | --- |
| Propose | The agent names the buyer, supplier, amount, currency and order. | A precise request with a unique identifier |
| Resolve | The service obtains identities, delegated rights and the current policy from authoritative sources. | Source versions and approval records |
| Decide and reserve | The gate checks the request against current state and commits the reservation atomically. | A decision tied to the request, rule and state change |
| Execute and reconcile | The executor submits only the reserved order and tracks the supplier’s response. | A receipt or a pending case for review |

### Two ways to supply the proof

**Verify a reusable checker.** For routine orders, prove once per policy version that the checker implements the reviewed rule. Run the checker on each request. Retain the inputs and result so an auditor can replay the decision. This approach keeps interactive theorem proving out of the purchasing path.

**Accept a proof with a plan.** A planner might propose conditional purchases from several vendors. Require evidence that every allowed branch stays within a reserved allocation. The receiving service fixes the statement, assumptions and permitted proof rules. It checks the submitted proof and confirms that its premises still hold before releasing each action.

Proof-carrying code and proof-carrying authentication established the precedent for asking a requester to supply checkable evidence. Recent work on proof-carrying contracts applies this approach directly to AI agents. Here, *proof-carrying agency* describes the resulting division of responsibility across planning, enforcement and audit. [7, 8, 9]

<!-- page -->

## What the budget owner should see

A budget owner asking “Why did the agent refuse my order?” needs a reason they can verify and a way to correct bad inputs. A proof term is useful to a checker. The human needs the facts and rule that determined this particular decision.

### Example decision record

> **Order P-42 was refused.** Equipment order P-41 had already reserved $6,000 of the $10,000 allocation. The proposed $5,000 order would exceed the limit by $1,000. No purchase was sent. The remaining allocation is $4,000.

| Evidence | Illustrative value |
| --- | --- |
| Scope | Purchasing team · budget B-17 · period Q4 · USD |
| Authority | Delegation D-8 · approved supplier S-12 |
| Decision basis | Spending rule v3 · ledger revision 38 · reservation P-41 |
| Calculation | $6,000 + $5,000 = $11,000 against a $10,000 cap |
| Review path | Check P-41 with the budget owner before requesting a change. |

The service should generate that account from the decision record. For replay, retain the exact request, effective policy, relevant state snapshot or durable reference, checker version and result. For an accepted order, also retain the reservation and external receipt. Give reviewers access only to the evidence they are authorized to inspect.

### A second kind of failure

Suppose a supplier appears under two names. A rule requiring additional approval above $7,500 per supplier per day will miss a pair of $4,000 orders if the system counts each alias separately. The arithmetic can be flawless while the identity mapping defeats the rule.

This is where a shared ontology earns its place. Domain experts define which legal entity counts as the supplier and which records establish that identity. The gate must use that mapping consistently. If the mapping is disputed, it can refer the order for review. The single-budget theorem makes no claim about this additional rule.

<!-- page -->

## Lean and AnTT as verification tools

Finding a proof can be expensive and unpredictable. A small checker can examine the resulting term against a fixed statement. That lets an organization delegate proof search to an agent while retaining control over the theorem the agent must prove.

### The same induction in AnTT

```antt
pub run_safe : (cap used : ℕ) (xs : List ℕ) → used ≤ cap → run cap used xs ≤ cap
unfolding run
run_safe cap used [] h = h
run_safe cap used (x ∷ xs) h =
    run_safe cap (step cap used x) xs (step_safe cap used x h)
```

AnTT makes the induction explicit as a recursive proof. The empty list returns the initial evidence. The nonempty clause uses the proof for the first request to justify the recursive call. Lean’s induction tactic constructs a proof of the corresponding claim. The two proofs stand on their own. Equivalence between the formalizations remains unproved.

### Where immutability helps

Anthropic’s Rattle project uses AnTT, a proof assistant based on Cartesian cubical type theory, for its contracts. Its tactics can depend on the expected type and local context without mutating a shared goal state. Its design also supports parallel checking and caching by declaration. A useful experiment would measure how these choices affect the cost of revising proofs generated by several agents. [6]

### What to trust

Use Lean for the pilot’s reference model and AnTT for a research comparison. Inspect the exact statement, dependencies and permitted axioms. Protect the definitions from changes by the agent trying to satisfy them. An agent that weakens the rule can make the proof easier while quietly changing the task. [5]

Anthropic describes AnTT and Rattle as research previews with known holes and advises against production use. A successful check is evidence about the supplied formalization under the checker’s assumptions. It offers no independent assurance about the supplier API, database or deployed application. [10]

<!-- page -->

## How far the evidence goes

Evidence for verified agent systems comes in several forms. A theorem about a model, a test of deployed code and a benchmark of agent behavior answer different questions. Teams deciding whether to delegate authority should ask for each by name.

### An engineering precedent

The Cedar authorization project maintains an executable Lean specification. Its proofs show that an applicable prohibition overrides a permit and that every allowed request has an explicit permit. Cedar also compares its production Rust implementation with the model through differential testing. This is a practical way to detect disagreements. Passing such tests leaves open the possibility of a mismatch on an untested input. [11, 12]

### Results from agent research

**LeanGuard** checks proposed tool calls against policies that can refer to earlier events. The authors prove that their decision procedure agrees with the formal semantics. They also identify a crucial limit. Turning conversational consent into a trusted approval record falls outside the proof. A user saying “that looks fine” may be commenting on a quote or authorizing a purchase. [13]

**TAP** starts with an institution’s operating procedures in Lean. Its authors prove properties of a guard, translate it into a runtime plugin and test the translation against the model. On 680 held-out tasks across seven SOPBench domains, they report 100% constraint satisfaction. Their stricter measure of compliant task completion across all three trials was 85.2% for DeepSeek-V4.1-Flash and 80.4% for Qwen4-35B-A3B. [14]

### Why the distinction matters

An agent can remain within its authority and still fail the assignment. A guarantee of procedural compliance says little about the quality of the goods, the price obtained or whether the buyer needed them. Evaluate those outcomes separately. Both agent studies are preprints, and the reported benchmark results belong to their authors.

The budget example in this paper contributes a narrower, reproducible result. Both checkers accept the two update rules and the bound on serial executions. Both also accept a calculation showing that stale decisions can jointly exceed that bound. No production purchasing system was evaluated.

<!-- page -->

## When to grant an agent authority

Choose one team, one budget and one way to place an order. Start with historical decisions and a simulated supplier. Compare the proposed gate with existing controls on the same requests. Keep the current approval process in charge until the pilot can explain discrepancies and survive failures.

### What to test before granting authority

| Exercise | Evidence required to proceed |
| --- | --- |
| Review the rule | The budget owner resolves boundary cases, including exact fits, cancelled orders and the accounting period cutover. |
| Challenge the checker | An independent reviewer confirms the statement. Proofs cover the cap and the treatment of requests that fit or exceed it. |
| Submit concurrent orders | Tests force stale reads, crashes and retries. Each delivered order has exactly one matching reservation. |
| Try every route | A review of credentials and integrations accounts for every write by a person, batch job or agent. Each path must preserve the same cap. |
| Replay a decision | A reviewer can reconstruct the result from retained evidence, identify a false premise and route a correction to its owner. |

### Compare costs and outcomes

Track unauthorized commitments, valid orders wrongly refused, completed tasks, review time and decision latency. Record the engineering time needed to change a policy and rerun its proofs. Compare a verified checker against a simpler transactional control. For a single cap, the simpler control may be sufficient. Verification becomes more attractive as delegation, exceptions and overlapping policies make interactions harder to audit.

### The decision

Pause expansion after any unexplained overcommitment, bypass or missing receipt. Expand only when the budget owner accepts the remaining assumptions and the observed cost of false refusals. Repeat the review when adding a tool, a new policy or a second source of truth.

**The first design question is what the agent can commit on someone else’s behalf.** Define that limit in terms a person can challenge, prove what the enforcement mechanism preserves, and give the person evidence that the mechanism governed this action.

<!-- page -->

## Sources and reproducibility

### Semantic Web and validation

1. T. Berners-Lee, J. Hendler and O. Lassila. [The Semantic Web](https://www.cs.cmu.edu/~fgandon/lecture/licence_travaux_etude2002/TheSemanticWeb/). Scientific American, May 2001.
2. W3C. [OWL 2 Web Ontology Language Primer](https://www.w3.org/TR/owl2-primer/). Second edition, 2012. See section 2 on open-world semantics.
3. W3C. [Shapes Constraint Language (SHACL)](https://www.w3.org/TR/shacl/). Recommendation, 2017.
4. W3C. [OWL 2 Web Ontology Language Profiles](https://www.w3.org/TR/owl2-profiles/). Second edition, 2012. See table 10 on reasoning complexity.

### Verification and delegated authority

5. Lean project. [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/). Lean Language Reference.
6. Anthropic. [AnTT](https://github.com/anthropics/rattle/blob/main/antt/README.md). Rattle proof assistant, design and trusted base, 2026.
7. G. C. Necula. [Proof-Carrying Code](https://personal.utdallas.edu/~hamlen/Papers/necula97proofcarrying.pdf). POPL, 1997.
8. A. W. Appel and E. W. Felten. [Proof-Carrying Authentication](https://www.cs.princeton.edu/~appel/papers/says.pdf). ACM CCS, 1999.
9. C. Ciliberto, A. Rudi and E. Tassi. [Proof-Carrying Contracts: Commitments AI Agents Cannot Break](https://arxiv.org/abs/2610.28484). Preprint, October 2026.
10. Anthropic. [Rattle security considerations](https://github.com/anthropics/rattle#security-considerations). Research preview, 2026.

### Implementations and studies

11. Cedar project. [Cedar Lean specification and verified properties](https://github.com/cedar-policy/cedar-spec/blob/main/cedar-lean/README.md).
12. Cedar project. [Security and the Cedar development process](https://github.com/cedar-policy/cedar-docs/blob/main/docs/collections/_other/security.md).
13. S. Sankar et al. [LeanGuard: Lean-Verified Guardrails for Tool-Using Agents](https://arxiv.org/html/2611.02332v1). Preprint, November 2026.
14. J.-J. Shao et al. [AI Agent Governance with Formal Verification](https://arxiv.org/html/2612.19882v1). Preprint, December 2026.

### Reproducing the example

The accompanying [proof files and instructions](https://github.com/firstpair/verification-over-ontology/blob/main/proofs/README.md) use Lean 4.37.1 and AnTT from Rattle revision `3237c149`. Lean reported no axiom dependencies for `fits`, `exceeds` or `run_safe`. AnTT checked 11 declarations without holes using the native natural number extension. The files cover the serial model and the stale-read counterexample.
