# Reviewing, merging and closing pull requests

## Rules

1. **Never merge a pull request without consulting the user.** Merging is the user's
   decision.
2. **Every review comment is addressed before merge**: fixed, or answered with a reason. An
   acknowledgement is not enough. "No sorry, CI passes" is not a review.
3. **Closing a pull request loses its unique code.** Before closing, check that each
   definition and theorem it introduces is on `main` or in another open pull request. If
   something would be lost, say so in the closing comment and open an issue. Do not close a
   superseded pull request until its replacement is clean and linked.
4. After any fix commit, wait for CI and for new review comments before calling the pull
   request ready.

## Where comments live

A pull request has three separate places for comments. Read all three in full: reviewers
sometimes put a line-level finding in a summary or a conversation comment.

```bash
REPO=LionSR/TNLean; PR=198
gh api "repos/$REPO/pulls/$PR/comments"   # inline, on diff lines
gh api "repos/$REPO/issues/$PR/comments"  # the conversation
gh api "repos/$REPO/pulls/$PR/reviews"    # review verdicts and summaries
```

Whether an inline thread is settled is recorded only in GraphQL
(`pullRequest.reviewThreads.nodes { isResolved isOutdated }`); the REST field `line` does not
tell. An unresolved thread that is not outdated must be addressed; an outdated one still
needs a look.

## Titles and bodies

Titles, bodies and labels follow [`CONTRIBUTING.md`](CONTRIBUTING.md). Correct generated
titles before merging. Keep issue titles free of brackets: they end up in branch names.

## Blueprint

A pull request that adds or renames a declaration updates its blueprint entry in the same
change. Blueprint prose follows [`blueprint_style_guide.md`](blueprint_style_guide.md);
generated entries tend to leak Lean names, Lean types and implementation vocabulary into
the text.

## Asking the agent

`@claude` in an issue, a comment or a review starts a one-off task
([`ci-automation.md`](ci-automation.md)). In an issue it starts from `main` and opens its own
pull request. Editing an existing issue body does not start a task; post a comment. A
question that needs a mathematical decision goes to a person.
