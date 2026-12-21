# Two agents, two correct answers, and a missing $1,000

![An origami crane carries a sealed envelope over a network of lights on the globe.](assets/verification-over-ontology-headboard.png)

I’d like to show you two purchase orders. Which one should we turn down?

- P-41 buys $6,000 of equipment.
- P-42 buys $5,000 of supplies.

There’s $10,000 in the budget. Both vendors are approved. Both orders have the right signatures. And the two AI agents doing the buying agree down to the last detail about which budget they’re spending.

I’ve even given them the same program to check their arithmetic.

They place both orders.

## What did the agents agree on?

I work on [QueryGraph](https://querygraph.ai/), so I’m particularly interested in the trouble you can get into *after* you’ve settled what the words mean.

Imagine that the equipment catalog calls our account a cost center and the supplies catalog calls it a project. It would be quite an achievement to get both systems to resolve those names to the same budget, B-17, for the same quarter, in the same currency. That’s exactly the sort of work I want a shared ontology to do.

Now open the two agents’ logs and look for the field called **already committed**.

Both logs say **$0**.

That’s the whole trick. The first agent checked whether $6,000 would fit in an empty budget. The second checked whether $5,000 would fit in an empty budget. We had one empty budget and we used it twice.

## A theorem you can beat with one line of code

In my new white paper, [*Verification over Ontology*](https://firstpair.org/books/verification-over-ontology/), I start with a promise a budget owner might reasonably expect us to keep. After any number of orders, the amount committed must stay within the cap.

Here’s a program that keeps that promise, provided we start within the cap. Switch between Lean and AnTT to see the same trick in both languages.

```lean
def step (cap used amount : Nat) : Nat := used
```

```antt
pub step : ℕ → ℕ → ℕ → ℕ
step cap used amount = used
```

Try it on a $20 order. Try it on a $2 order. The purchasing department will have an excellent year for savings.

That silly little program is why I like writing the theorem down early. It took one line to find a hole in my description of a perfectly ordinary job.

I want two more promises. If the order fits, the total must go up by exactly the amount of the order. If it doesn’t fit, the total must stay put. Here’s the rule we check in the paper.

```lean
def step (cap used amount : Nat) : Nat :=
  if used + amount ≤ cap then used + amount else used

theorem fits (cap used amount : Nat) (h : used + amount ≤ cap) :
    step cap used amount = used + amount := by
  exact ite_eq_left h

theorem exceeds (cap used amount : Nat) (h : cap < used + amount) :
    step cap used amount = used := by
  exact ite_eq_right (Nat.not_le_of_lt h)

theorem step_safe (cap used amount : Nat) (h : used ≤ cap) :
    step cap used amount ≤ cap := by
  unfold step
  split
  · assumption
  · exact h
```

```antt
pub step : ℕ → ℕ → ℕ → ℕ
step cap used amount = cond (leb (used + amount) cap) (used + amount) used

pub fits : (cap used amount : ℕ) → used + amount ≤ cap →
    step cap used amount ≡ used + amount
unfolding step
fits cap used amount h = grind

pub exceeds : (cap used amount : ℕ) → cap < used + amount →
    step cap used amount ≡ used
unfolding step
exceeds cap used amount h = grind

pub step_safe : (cap used amount : ℕ) → used ≤ cap → step cap used amount ≤ cap
unfolding step
step_safe cap used amount h = grind
```

Now put the orders in a list. Start at zero, take the first order, and **pass the result to the next step**. Each step preserves the cap, so the same argument works for a list of any finite length. You can run the [Lean and AnTT examples](https://github.com/firstpair/verification-over-ontology/tree/main/proofs) yourself.

Look at the last line in each proof. Lean hands the new total to the induction hypothesis, `ih`. AnTT calls `run_safe` on the remaining orders. In both, `step_safe` supplies the evidence that the new total is still within budget.

```lean
def run (cap used : Nat) : List Nat → Nat
  | [] => used
  | x :: xs => run cap (step cap used x) xs

theorem run_safe (cap used : Nat) (xs : List Nat) (h : used ≤ cap) :
    run cap used xs ≤ cap := by
  induction xs generalizing used with
  | nil => exact h
  | cons x xs ih => exact ih _ (step_safe cap used x h)
```

```antt
pub run : ℕ → ℕ → List ℕ → ℕ
run cap used [] = used
run cap used (x ∷ xs) = run cap (step cap used x) xs

pub run_safe : (cap used : ℕ) (xs : List ℕ) → used ≤ cap → run cap used xs ≤ cap
unfolding run
run_safe cap used [] h = h
run_safe cap used (x ∷ xs) h =
    run_safe cap (step cap used x) xs (step_safe cap used x h)
```

That handoff from one order to the next is where the engineering starts.

## Who gets to spend the last $4,000?

Suppose both agents read version 17 of B-17. The equipment order gets there first. The purchasing service reserves $6,000 and advances the budget to version 18.

The supplies agent is still holding a perfectly good answer to a question about version 17.

I want the service that holds the supplier credentials to check the version and reserve the money in a single transaction. When the second reservation fails because the version changed, the service reads B-17 again. Now it has enough information to tell the buyer something useful.

> P-42 would put us $1,000 over budget. P-41 has reserved $6,000 for equipment. You have $4,000 left. We haven’t sent the supplies order.

The buyer can cut the order, ask to move money, or challenge the equipment reservation. I’d like that last option available, especially if the supplies are going to a clinic and the equipment is going to my office.

Remember my opening question? We still haven’t answered it. Either order can go first and the proof will hold. If the clinic should win, somebody has to say so in the policy.

## One more test before you hand over the credentials

Let the supplier receive P-41. Drop the reply.

Does the $6,000 suddenly become available again?

I’d keep the reservation pending until we know what happened. A timeout tells us how long we waited. It tells us very little about whether a truck is on its way.

The proof in the paper covers the serial rule. Showing that a running service, with concurrent buyers, retries and lost replies, always produces commitments consistent with that rule is still an open job. If you’re reviewing an agent that can spend money, ask the team to walk you through that lost reply. Watch what happens to the balance while everyone waits.

[Read the white paper](https://firstpair.org/read/verification-over-ontology/) · [PDF](https://firstpair.org/verification-over-ontology/pdf/) · [EPUB](https://firstpair.org/verification-over-ontology/epub/) · [Source and proofs](https://github.com/firstpair/verification-over-ontology)
