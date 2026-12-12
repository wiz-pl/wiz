using Microsoft.EntityFrameworkCore;
using System.Collections.Generic;
using System.Threading;
using System.Threading.Tasks;

namespace Fixtures;

// A6 ("a read is one statement") fixture. `ReadTwiceAsync` issues two materialising
// reads, `ReadThroughHelperAsync` calls a read helper and then materialises another
// query, and `ReadOnceAsync` is the single-read control. The read-count rule flags the
// first two and stays silent on the third; `WidgetTotals.ReadAsync` itself has one read.
public sealed class WidgetReader(DbContext db)
{
    public async Task<int> ReadTwiceAsync(CancellationToken cancellationToken)
    {
        var small = await db.Set<Widget>().Where(w => true).ToListAsync(cancellationToken);
        var large = await db.Set<Widget>().Where(w => false).ToListAsync(cancellationToken);
        return small.Count + large.Count;
    }

    public async Task<int> ReadOnceAsync(CancellationToken cancellationToken)
    {
        var all = await db.Set<Widget>().ToListAsync(cancellationToken);
        return all.Count;
    }

    public async Task<int> ReadThroughHelperAsync(CancellationToken cancellationToken)
    {
        var total = await WidgetTotals.ReadAsync(db, cancellationToken);
        var all = await db.Set<Widget>().ToListAsync(cancellationToken);
        return total + all.Count;
    }
}

public static class WidgetTotals
{
    public static async Task<int> ReadAsync(DbContext db, CancellationToken cancellationToken)
    {
        var all = await db.Set<Widget>().ToListAsync(cancellationToken);
        return all.Count;
    }
}
